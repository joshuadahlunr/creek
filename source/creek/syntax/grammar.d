/// Canonical `libparse` PEG + Pratt grammar loader for Creek and strict ISO C23.
/// Loads [creek.peg](../../creek.peg) once per dialect via `parse.peg.parsePegInto` and parses preprocessed source directly into a shared `ecrs.context.Context`.
module creek.syntax.grammar;

static import creek.driver;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import parse.cst;
static import parse.fixit;
static import parse.grammar;
static import parse.peg;
static import parse.vm;

@nogc nothrow:


// --- public types and constants ----------------------------------------------

/// Embedded canonical PEG grammar text from `creek.peg`.
enum string creekPegSource = import("creek.peg");

/// Strict C23 dialect overlay keeping plain Creek extension words as ordinary C identifiers and disabling Creek-only grammar forms.
enum string strictC23Overlay =
	"CreekOnlyKeywords <- <never>\n" ~
	"creek_member_item <- <never>\n" ~
	"creek_member_storage_decl <- <never>\n" ~
	"qualified_type_call_seg <- <never>\n" ~
	"slice_type_brackets <- <never>\n" ~
	"array_type_brackets <- <never>\n" ~
	"slice_suffix <- <never>\n" ~
	"for_range_header <- <never>\n" ~
	"enum_struct_specifier <- <never>\n" ~
	"enum_union_specifier <- <never>\n" ~
	"comptime_enum_union_item <- <never>\n" ~
	"variant_pattern <- <never>\n" ~
	"lambda_expression <- <never>\n" ~
	"comptime_top_item <- <never>\n" ~
	"comptime_member_item <- <never>\n" ~
	"comptime_statement <- <never>\n" ~
	"jump_payload <- <never>\n" ~
	"member_default_init <- <never>\n" ~
	"designated_braced_initializer <- <never>\n" ~
	"target_braced_initializer <- <never>\n" ~
	"creek_type_initializer <- <never>\n" ~
	"scoped_cond_init <- <never>\n" ~
	"pattern_cond <- <never>\n" ~
	"destructuring_declaration <- <never>\n" ~
	"qualified_variant_braced_expr <- <never>\n" ~
	"target_variant_expr <- <never>\n" ~
	"optional_member_suffix <- <never>\n" ~
	"or_jump_expr <- <never>\n" ~
	"or_error_bind <- <never>\n" ~
	"creek_trailing_comma <- <never>\n" ~
	"parameter_default_init <- <never>\n" ~
	"auto_type_placeholder <- <never>\n" ~
	"qualified_member_name <- <never>\n" ~
	"raw_string_literal <- <never>\n" ~
	"kw_compiles <- '_Compiles' !IdentContinue _\n" ~
	"kw_defer <- '_Defer' !IdentContinue _\n" ~
	"kw_export <- '_Export' !IdentContinue _\n" ~
	"kw_import <- '_Import' !IdentContinue _\n" ~
	"kw_language <- '_Language' !IdentContinue _\n" ~
	"kw_namespace <- '_Namespace' !IdentContinue _\n" ~
	"kw_operator <- '_Operator' !IdentContinue _\n" ~
	"kw_or <- '_Or' !IdentContinue _\n" ~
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
	parse.grammar.RuleId structOrUnion = parse.grammar.invalidRule; /// `struct_or_union` rule id.
	parse.grammar.RuleId memberDeclaration = parse.grammar.invalidRule; /// `member_declaration` rule id.
	parse.grammar.RuleId creekMemberItem = parse.grammar.invalidRule; /// `creek_member_item` rule id.
	parse.grammar.RuleId creekMemberStorageDecl = parse.grammar.invalidRule; /// `creek_member_storage_decl` rule id.
	parse.grammar.RuleId memberDeclarator = parse.grammar.invalidRule; /// `member_declarator` rule id.
	parse.grammar.RuleId memberDefaultInit = parse.grammar.invalidRule; /// `member_default_init` rule id.
	parse.grammar.RuleId specifierQualifierList = parse.grammar.invalidRule; /// `specifier_qualifier_list` rule id.
	parse.grammar.RuleId enumStructSpecifier = parse.grammar.invalidRule; /// `enum_struct_specifier` rule id.
	parse.grammar.RuleId enumUnionSpecifier = parse.grammar.invalidRule; /// `enum_union_specifier` rule id.
	parse.grammar.RuleId enumUnionMember = parse.grammar.invalidRule; /// `enum_union_member` rule id.
	parse.grammar.RuleId enumUnionVariant = parse.grammar.invalidRule; /// `enum_union_variant` rule id.
	parse.grammar.RuleId enumUnionInlineStruct = parse.grammar.invalidRule; /// `enum_union_inline_struct` rule id.
	parse.grammar.RuleId enumUnionParam = parse.grammar.invalidRule; /// `enum_union_param` rule id.
	parse.grammar.RuleId enumSpecifier = parse.grammar.invalidRule; /// `enum_specifier` rule id.
	parse.grammar.RuleId enumTypeSpecifier = parse.grammar.invalidRule; /// `enum_type_specifier` rule id.
	parse.grammar.RuleId enumerator = parse.grammar.invalidRule; /// `enumerator` rule id.
	parse.grammar.RuleId typeQualifier = parse.grammar.invalidRule; /// `type_qualifier` rule id.
	parse.grammar.RuleId declarator = parse.grammar.invalidRule; /// `declarator` rule id.
	parse.grammar.RuleId directDeclarator = parse.grammar.invalidRule; /// `direct_declarator` rule id.
	parse.grammar.RuleId operatorDeclaratorName = parse.grammar.invalidRule; /// `operator_declarator_name` rule id.
	parse.grammar.RuleId operatorScopePrefix = parse.grammar.invalidRule; /// `operator_scope_prefix` rule id.
	parse.grammar.RuleId operatorFunctionId = parse.grammar.invalidRule; /// `operator_function_id` rule id.
	parse.grammar.RuleId operatorSymbol = parse.grammar.invalidRule; /// `operator_symbol` rule id.
	parse.grammar.RuleId conversionSpecifierQualifierList = parse.grammar.invalidRule; /// `conversion_specifier_qualifier_list` rule id.
	parse.grammar.RuleId conversionTypedefOrTypeCall = parse.grammar.invalidRule; /// `conversion_typedef_or_type_call` rule id.
	parse.grammar.RuleId conversionTypeName = parse.grammar.invalidRule; /// `conversion_type_name` rule id.
	parse.grammar.RuleId conversionFunctionId = parse.grammar.invalidRule; /// `conversion_function_id` rule id.
	parse.grammar.RuleId conversionFunctionDecl = parse.grammar.invalidRule; /// `conversion_function_decl` rule id.
	parse.grammar.RuleId pointer = parse.grammar.invalidRule; /// `pointer` rule id.
	parse.grammar.RuleId declaratorSuffix = parse.grammar.invalidRule; /// `declarator_suffix` rule id.
	parse.grammar.RuleId arrayDeclaratorSuffix = parse.grammar.invalidRule; /// `array_declarator_suffix` rule id.
	parse.grammar.RuleId functionDeclaratorSuffix = parse.grammar.invalidRule; /// `function_declarator_suffix` rule id.
	parse.grammar.RuleId parameterTypeList = parse.grammar.invalidRule; /// `parameter_type_list` rule id.
	parse.grammar.RuleId parameterDeclaration = parse.grammar.invalidRule; /// `parameter_declaration` rule id.
	parse.grammar.RuleId parameterDefaultInit = parse.grammar.invalidRule; /// `parameter_default_init` rule id.
	parse.grammar.RuleId typeBrackets = parse.grammar.invalidRule; /// `type_brackets` rule id.
	parse.grammar.RuleId sliceTypeBrackets = parse.grammar.invalidRule; /// `slice_type_brackets` rule id.
	parse.grammar.RuleId arrayTypeBrackets = parse.grammar.invalidRule; /// `array_type_brackets` rule id.
	parse.grammar.RuleId abstractDeclarator = parse.grammar.invalidRule; /// `abstract_declarator` rule id.
	parse.grammar.RuleId directAbstractDeclarator = parse.grammar.invalidRule; /// `direct_abstract_declarator` rule id.
	parse.grammar.RuleId typeName = parse.grammar.invalidRule; /// `type_name` rule id.
	parse.grammar.RuleId initDeclarator = parse.grammar.invalidRule; /// `init_declarator` rule id.
	parse.grammar.RuleId gnuAsmLabel = parse.grammar.invalidRule; /// `gnu_asm_label` rule id.
	parse.grammar.RuleId initializer = parse.grammar.invalidRule; /// `initializer` rule id.
	parse.grammar.RuleId bracedInitializer = parse.grammar.invalidRule; /// `braced_initializer` rule id.
	parse.grammar.RuleId designatedBracedInitializer = parse.grammar.invalidRule; /// `designated_braced_initializer` rule id.
	parse.grammar.RuleId targetBracedInitializer = parse.grammar.invalidRule; /// `target_braced_initializer` rule id.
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
	parse.grammar.RuleId scopedCondInit = parse.grammar.invalidRule; /// `scoped_cond_init` rule id.
	parse.grammar.RuleId patternCond = parse.grammar.invalidRule; /// `pattern_cond` rule id.
	parse.grammar.RuleId destructuringDeclaration = parse.grammar.invalidRule; /// `destructuring_declaration` rule id.
	parse.grammar.RuleId iterationStatement = parse.grammar.invalidRule; /// `iteration_statement` rule id.
	parse.grammar.RuleId forHeader = parse.grammar.invalidRule; /// `for_header` rule id.
	parse.grammar.RuleId forRangeHeader = parse.grammar.invalidRule; /// `for_range_header` rule id.
	parse.grammar.RuleId rangeIterable = parse.grammar.invalidRule; /// `range_iterable` rule id.
	parse.grammar.RuleId rangeForOp = parse.grammar.invalidRule; /// `range_for_op` rule id.
	parse.grammar.RuleId forInit = parse.grammar.invalidRule; /// `for_init` rule id.
	parse.grammar.RuleId jumpStatement = parse.grammar.invalidRule; /// `jump_statement` rule id.
	parse.grammar.RuleId jumpPayload = parse.grammar.invalidRule; /// `jump_payload` rule id.
	parse.grammar.RuleId expression = parse.grammar.invalidRule; /// `expression` rule id.
	parse.grammar.RuleId assignmentExpression = parse.grammar.invalidRule; /// `assignment_expression` rule id.
	parse.grammar.RuleId assignmentOperator = parse.grammar.invalidRule; /// `assignment_operator` rule id.
	parse.grammar.RuleId orExpression = parse.grammar.invalidRule; /// `or_expression` rule id.
	parse.grammar.RuleId orStep = parse.grammar.invalidRule; /// `or_step` rule id.
	parse.grammar.RuleId orErrorBind = parse.grammar.invalidRule; /// `or_error_bind` rule id.
	parse.grammar.RuleId conditionalExpression = parse.grammar.invalidRule; /// `conditional_expression` rule id.
	parse.grammar.RuleId orJumpExpr = parse.grammar.invalidRule; /// `or_jump_expr` rule id.
	parse.grammar.RuleId orJumpPayload = parse.grammar.invalidRule; /// `or_jump_payload` rule id.
	parse.grammar.RuleId constantExpression = parse.grammar.invalidRule; /// `constant_expression` rule id.
	parse.grammar.RuleId binaryExpression = parse.grammar.invalidRule; /// `binary_expression` rule id.
	parse.grammar.RuleId castExpression = parse.grammar.invalidRule; /// `cast_expression` rule id.
	parse.grammar.RuleId unaryExpression = parse.grammar.invalidRule; /// `unary_expression` rule id.
	parse.grammar.RuleId unaryOperator = parse.grammar.invalidRule; /// `unary_operator` rule id.
	parse.grammar.RuleId postfixExpression = parse.grammar.invalidRule; /// `postfix_expression` rule id.
	parse.grammar.RuleId compoundLiteral = parse.grammar.invalidRule; /// `compound_literal` rule id.
	parse.grammar.RuleId qualifiedVariantBracedExpr = parse.grammar.invalidRule; /// `qualified_variant_braced_expr` rule id.
	parse.grammar.RuleId targetVariantExpr = parse.grammar.invalidRule; /// `target_variant_expr` rule id.
	parse.grammar.RuleId postfixSuffix = parse.grammar.invalidRule; /// `postfix_suffix` rule id.
	parse.grammar.RuleId optionalMemberSuffix = parse.grammar.invalidRule; /// `optional_member_suffix` rule id.
	parse.grammar.RuleId sliceSuffix = parse.grammar.invalidRule; /// `slice_suffix` rule id.
	parse.grammar.RuleId sliceRangeOp = parse.grammar.invalidRule; /// `slice_range_op` rule id.
	parse.grammar.RuleId sliceBound = parse.grammar.invalidRule; /// `slice_bound` rule id.
	parse.grammar.RuleId qualifiedMemberName = parse.grammar.invalidRule; /// `qualified_member_name` rule id.
	parse.grammar.RuleId argumentExpression = parse.grammar.invalidRule; /// `argument_expression` rule id.
	parse.grammar.RuleId typeArgument = parse.grammar.invalidRule; /// `type_argument` rule id.
	parse.grammar.RuleId concreteTypeName = parse.grammar.invalidRule; /// `concrete_type_name` rule id.
	parse.grammar.RuleId derivedTypedefTypeName = parse.grammar.invalidRule; /// `derived_typedef_type_name` rule id.
	parse.grammar.RuleId derivedTypedefArrayTypeName = parse.grammar.invalidRule; /// `derived_typedef_array_type_name` rule id.
	parse.grammar.RuleId typeCallArgument = parse.grammar.invalidRule; /// `type_call_argument` rule id.
	parse.grammar.RuleId autoTypePlaceholder = parse.grammar.invalidRule; /// `auto_type_placeholder` rule id.
	parse.grammar.RuleId primaryExpression = parse.grammar.invalidRule; /// `primary_expression` rule id.
	parse.grammar.RuleId genericSelection = parse.grammar.invalidRule; /// `generic_selection` rule id.
	parse.grammar.RuleId genericAssociation = parse.grammar.invalidRule; /// `generic_association` rule id.
	parse.grammar.RuleId compilesExpression = parse.grammar.invalidRule; /// `compiles_expression` rule id.
	parse.grammar.RuleId lambdaExpression = parse.grammar.invalidRule; /// `lambda_expression` rule id.
	parse.grammar.RuleId lambdaCaptureList = parse.grammar.invalidRule; /// `lambda_capture_list` rule id.
	parse.grammar.RuleId lambdaCaptureItem = parse.grammar.invalidRule; /// `lambda_capture_item` rule id.
	parse.grammar.RuleId lambdaCaptureQual = parse.grammar.invalidRule; /// `lambda_capture_qual` rule id.
	parse.grammar.RuleId lambdaReturnType = parse.grammar.invalidRule; /// `lambda_return_type` rule id.
	parse.grammar.RuleId lambdaSelfName = parse.grammar.invalidRule; /// `lambda_self_name` rule id.
	parse.grammar.RuleId lambdaBody = parse.grammar.invalidRule; /// `lambda_body` rule id.
	parse.grammar.RuleId switchExpression = parse.grammar.invalidRule; /// `switch_expression` rule id.
	parse.grammar.RuleId patternSwitchBody = parse.grammar.invalidRule; /// `pattern_switch_body` rule id.
	parse.grammar.RuleId patternSwitchArm = parse.grammar.invalidRule; /// `pattern_switch_arm` rule id.
	parse.grammar.RuleId switchMixedColonArm = parse.grammar.invalidRule; /// `switch_mixed_colon_arm` rule id.
	parse.grammar.RuleId switchMixedArrowLabel = parse.grammar.invalidRule; /// `switch_mixed_arrow_label` rule id.
	parse.grammar.RuleId patternSwitchArmBody = parse.grammar.invalidRule; /// `pattern_switch_arm_body` rule id.
	parse.grammar.RuleId switchPatternList = parse.grammar.invalidRule; /// `switch_pattern_list` rule id.
	parse.grammar.RuleId switchPattern = parse.grammar.invalidRule; /// `switch_pattern` rule id.
	parse.grammar.RuleId structPattern = parse.grammar.invalidRule; /// `struct_pattern` rule id.
	parse.grammar.RuleId structFieldPattern = parse.grammar.invalidRule; /// `struct_field_pattern` rule id.
	parse.grammar.RuleId variantPattern = parse.grammar.invalidRule; /// `variant_pattern` rule id.
	parse.grammar.RuleId rangePattern = parse.grammar.invalidRule; /// `range_pattern` rule id.
	parse.grammar.RuleId typePattern = parse.grammar.invalidRule; /// `type_pattern` rule id.
	parse.grammar.RuleId scalarPattern = parse.grammar.invalidRule; /// `scalar_pattern` rule id.
	parse.grammar.RuleId patternConstAtom = parse.grammar.invalidRule; /// `pattern_const_atom` rule id.
	parse.grammar.RuleId labeledExpression = parse.grammar.invalidRule; /// `labeled_expression` rule id.
	parse.grammar.RuleId deferStatement = parse.grammar.invalidRule; /// `defer_statement` rule id.
	parse.grammar.RuleId errorDeferPrefix = parse.grammar.invalidRule; /// `error_defer_prefix` rule id.
	parse.grammar.RuleId importDeclaration = parse.grammar.invalidRule; /// `import_declaration` rule id.
	parse.grammar.RuleId pragmaPackDirective = parse.grammar.invalidRule; /// `pragma_pack_directive` rule id.
	parse.grammar.RuleId gnuStatementExpression = parse.grammar.invalidRule; /// `gnu_statement_expression` rule id.
	parse.grammar.RuleId namespaceDeclaration = parse.grammar.invalidRule; /// `namespace_declaration` rule id.
	parse.grammar.RuleId usingDeclaration = parse.grammar.invalidRule; /// `using_declaration` rule id.
	parse.grammar.RuleId usingMemberField = parse.grammar.invalidRule; /// `using_member_field` rule id.
	parse.grammar.RuleId languageBlock = parse.grammar.invalidRule; /// `language_block` rule id.
	parse.grammar.RuleId languageName = parse.grammar.invalidRule; /// `language_name` rule id.
	parse.grammar.RuleId matchingBraces = parse.grammar.invalidRule; /// `matching_braces` rule id.
	parse.grammar.RuleId rawStringBody = parse.grammar.invalidRule; /// `raw_string_body` rule id.
	parse.grammar.RuleId unittestDeclaration = parse.grammar.invalidRule; /// `unittest_declaration` rule id.
	parse.grammar.RuleId comptimeTopItem = parse.grammar.invalidRule; /// `comptime_top_item` rule id.
	parse.grammar.RuleId comptimeIfTop = parse.grammar.invalidRule; /// `comptime_if_top` rule id.
	parse.grammar.RuleId comptimeIfTopTail = parse.grammar.invalidRule; /// `comptime_if_top_tail` rule id.
	parse.grammar.RuleId comptimeSwitchTop = parse.grammar.invalidRule; /// `comptime_switch_top` rule id.
	parse.grammar.RuleId comptimeTopSwitchArm = parse.grammar.invalidRule; /// `comptime_top_switch_arm` rule id.
	parse.grammar.RuleId comptimeLoopTop = parse.grammar.invalidRule; /// `comptime_loop_top` rule id.
	parse.grammar.RuleId comptimeTopBlock = parse.grammar.invalidRule; /// `comptime_top_block` rule id.
	parse.grammar.RuleId comptimeStatement = parse.grammar.invalidRule; /// `comptime_statement` rule id.
	parse.grammar.RuleId comptimeMemberItem = parse.grammar.invalidRule; /// `comptime_member_item` rule id.
	parse.grammar.RuleId comptimeMemberIf = parse.grammar.invalidRule; /// `comptime_member_if` rule id.
	parse.grammar.RuleId comptimeMemberIfTail = parse.grammar.invalidRule; /// `comptime_member_if_tail` rule id.
	parse.grammar.RuleId comptimeMemberSwitch = parse.grammar.invalidRule; /// `comptime_member_switch` rule id.
	parse.grammar.RuleId comptimeMemberSwitchArm = parse.grammar.invalidRule; /// `comptime_member_switch_arm` rule id.
	parse.grammar.RuleId comptimeMemberLoop = parse.grammar.invalidRule; /// `comptime_member_loop` rule id.
	parse.grammar.RuleId comptimeMemberBlock = parse.grammar.invalidRule; /// `comptime_member_block` rule id.
	parse.grammar.RuleId comptimeEnumUnionItem = parse.grammar.invalidRule; /// `comptime_enum_union_item` rule id.
	parse.grammar.RuleId comptimeEnumUnionIf = parse.grammar.invalidRule; /// `comptime_enum_union_if` rule id.
	parse.grammar.RuleId comptimeEnumUnionIfTail = parse.grammar.invalidRule; /// `comptime_enum_union_if_tail` rule id.
	parse.grammar.RuleId comptimeEnumUnionSwitch = parse.grammar.invalidRule; /// `comptime_enum_union_switch` rule id.
	parse.grammar.RuleId comptimeEnumUnionSwitchArm = parse.grammar.invalidRule; /// `comptime_enum_union_switch_arm` rule id.
	parse.grammar.RuleId comptimeEnumUnionLoop = parse.grammar.invalidRule; /// `comptime_enum_union_loop` rule id.
	parse.grammar.RuleId comptimeEnumUnionBlock = parse.grammar.invalidRule; /// `comptime_enum_union_block` rule id.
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
	parse.grammar.RuleId stringLiterals = parse.grammar.invalidRule; /// `string_literals` rule id.
	parse.grammar.RuleId stringLiteral = parse.grammar.invalidRule; /// `string_literal` rule id.
	parse.grammar.RuleId headerAngleLiteral = parse.grammar.invalidRule; /// `header_angle_literal` rule id.
	parse.grammar.RuleId opMul = parse.grammar.invalidRule; /// Pratt `*` arm rule id.
	parse.grammar.RuleId opDiv = parse.grammar.invalidRule; /// Pratt `/` arm rule id.
	parse.grammar.RuleId opRem = parse.grammar.invalidRule; /// Pratt `%` arm rule id.
	parse.grammar.RuleId opAdd = parse.grammar.invalidRule; /// Pratt `+` arm rule id.
	parse.grammar.RuleId opSub = parse.grammar.invalidRule; /// Pratt `-` arm rule id.
	parse.grammar.RuleId opShl = parse.grammar.invalidRule; /// Pratt `<<` arm rule id.
	parse.grammar.RuleId opShr = parse.grammar.invalidRule; /// Pratt `>>` arm rule id.
	parse.grammar.RuleId opSpaceship = parse.grammar.invalidRule; /// Pratt `<=>` arm rule id.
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
	parse.fixit.FixitTable fixits; /// Compiled declarative `@fixit` table for Creek diagnostics; owned.
	RuleIds rules; /// Cached `RuleId` handles into `compiled`.
	creek.driver.Dialect dialect = creek.driver.Dialect.strictC23; /// Active language dialect.
	bool hasFixits = false; /// True when `fixits` compiled cleanly and should advise recovery.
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
	if (dialect == creek.driver.Dialect.creek && fp.dynarray.size(builder.fixits.examples) > 0) {
		grammar.fixits = parse.fixit.compileFixits(grammar.compiled, builder.fixits);
		grammar.hasFixits = grammar.fixits.ok;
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
	parse.fixit.free(grammar.fixits);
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
	if (grammar.hasFixits && entry == GrammarEntry.translationUnit
		&& options.advisor.tryErrorProduction is null && options.advisor.matchFingerprint is null)
		options.advisor = parse.fixit.advisorFor(grammar.fixits);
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
/// auto parsed = parseDocument(grammar, "int add(int a, int b) { return a + b; }");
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
	rules.structOrUnion = parse.grammar.findCompiledRule(compiled, "struct_or_union");
	rules.memberDeclaration = parse.grammar.findCompiledRule(compiled, "member_declaration");
	rules.creekMemberItem = parse.grammar.findCompiledRule(compiled, "creek_member_item");
	rules.creekMemberStorageDecl = parse.grammar.findCompiledRule(compiled, "creek_member_storage_decl");
	rules.memberDeclarator = parse.grammar.findCompiledRule(compiled, "member_declarator");
	rules.specifierQualifierList = parse.grammar.findCompiledRule(compiled, "specifier_qualifier_list");
	rules.enumStructSpecifier = parse.grammar.findCompiledRule(compiled, "enum_struct_specifier");
	rules.enumUnionSpecifier = parse.grammar.findCompiledRule(compiled, "enum_union_specifier");
	rules.enumUnionMember = parse.grammar.findCompiledRule(compiled, "enum_union_member");
	rules.enumUnionVariant = parse.grammar.findCompiledRule(compiled, "enum_union_variant");
	rules.enumUnionInlineStruct = parse.grammar.findCompiledRule(compiled, "enum_union_inline_struct");
	rules.enumUnionParam = parse.grammar.findCompiledRule(compiled, "enum_union_param");
	rules.enumSpecifier = parse.grammar.findCompiledRule(compiled, "enum_specifier");
	rules.enumTypeSpecifier = parse.grammar.findCompiledRule(compiled, "enum_type_specifier");
	rules.enumerator = parse.grammar.findCompiledRule(compiled, "enumerator");
	rules.typeQualifier = parse.grammar.findCompiledRule(compiled, "type_qualifier");
	rules.declarator = parse.grammar.findCompiledRule(compiled, "declarator");
	rules.directDeclarator = parse.grammar.findCompiledRule(compiled, "direct_declarator");
	rules.operatorDeclaratorName = parse.grammar.findCompiledRule(compiled, "operator_declarator_name");
	rules.operatorScopePrefix = parse.grammar.findCompiledRule(compiled, "operator_scope_prefix");
	rules.operatorFunctionId = parse.grammar.findCompiledRule(compiled, "operator_function_id");
	rules.operatorSymbol = parse.grammar.findCompiledRule(compiled, "operator_symbol");
	rules.conversionSpecifierQualifierList = parse.grammar.findCompiledRule(compiled, "conversion_specifier_qualifier_list");
	rules.conversionTypedefOrTypeCall = parse.grammar.findCompiledRule(compiled, "conversion_typedef_or_type_call");
	rules.conversionTypeName = parse.grammar.findCompiledRule(compiled, "conversion_type_name");
	rules.conversionFunctionId = parse.grammar.findCompiledRule(compiled, "conversion_function_id");
	rules.conversionFunctionDecl = parse.grammar.findCompiledRule(compiled, "conversion_function_decl");
	rules.pointer = parse.grammar.findCompiledRule(compiled, "pointer");
	rules.declaratorSuffix = parse.grammar.findCompiledRule(compiled, "declarator_suffix");
	rules.arrayDeclaratorSuffix = parse.grammar.findCompiledRule(compiled, "array_declarator_suffix");
	rules.functionDeclaratorSuffix = parse.grammar.findCompiledRule(compiled, "function_declarator_suffix");
	rules.parameterTypeList = parse.grammar.findCompiledRule(compiled, "parameter_type_list");
	rules.parameterDeclaration = parse.grammar.findCompiledRule(compiled, "parameter_declaration");
	rules.parameterDefaultInit = parse.grammar.findCompiledRule(compiled, "parameter_default_init");
	rules.typeBrackets = parse.grammar.findCompiledRule(compiled, "type_brackets");
	rules.sliceTypeBrackets = parse.grammar.findCompiledRule(compiled, "slice_type_brackets");
	rules.arrayTypeBrackets = parse.grammar.findCompiledRule(compiled, "array_type_brackets");
	rules.abstractDeclarator = parse.grammar.findCompiledRule(compiled, "abstract_declarator");
	rules.directAbstractDeclarator = parse.grammar.findCompiledRule(compiled, "direct_abstract_declarator");
	rules.typeName = parse.grammar.findCompiledRule(compiled, "type_name");
	rules.initDeclarator = parse.grammar.findCompiledRule(compiled, "init_declarator");
	rules.gnuAsmLabel = parse.grammar.findCompiledRule(compiled, "gnu_asm_label");
	rules.initializer = parse.grammar.findCompiledRule(compiled, "initializer");
	rules.bracedInitializer = parse.grammar.findCompiledRule(compiled, "braced_initializer");
	rules.designatedBracedInitializer = parse.grammar.findCompiledRule(compiled, "designated_braced_initializer");
	rules.targetBracedInitializer = parse.grammar.findCompiledRule(compiled, "target_braced_initializer");
	rules.memberDefaultInit = parse.grammar.findCompiledRule(compiled, "member_default_init");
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
	rules.scopedCondInit = parse.grammar.findCompiledRule(compiled, "scoped_cond_init");
	rules.patternCond = parse.grammar.findCompiledRule(compiled, "pattern_cond");
	rules.destructuringDeclaration = parse.grammar.findCompiledRule(compiled, "destructuring_declaration");
	rules.iterationStatement = parse.grammar.findCompiledRule(compiled, "iteration_statement");
	rules.forHeader = parse.grammar.findCompiledRule(compiled, "for_header");
	rules.forInit = parse.grammar.findCompiledRule(compiled, "for_init");
	cacheRangeAndSliceRuleIds(compiled, rules);
	rules.jumpStatement = parse.grammar.findCompiledRule(compiled, "jump_statement");
	rules.jumpPayload = parse.grammar.findCompiledRule(compiled, "jump_payload");
	rules.expression = parse.grammar.findCompiledRule(compiled, "expression");
	rules.assignmentExpression = parse.grammar.findCompiledRule(compiled, "assignment_expression");
	rules.assignmentOperator = parse.grammar.findCompiledRule(compiled, "assignment_operator");
	rules.orExpression = parse.grammar.findCompiledRule(compiled, "or_expression");
	rules.orStep = parse.grammar.findCompiledRule(compiled, "or_step");
	rules.orErrorBind = parse.grammar.findCompiledRule(compiled, "or_error_bind");
	rules.conditionalExpression = parse.grammar.findCompiledRule(compiled, "conditional_expression");
	rules.orJumpExpr = parse.grammar.findCompiledRule(compiled, "or_jump_expr");
	rules.orJumpPayload = parse.grammar.findCompiledRule(compiled, "or_jump_payload");
	rules.constantExpression = parse.grammar.findCompiledRule(compiled, "constant_expression");
	rules.binaryExpression = parse.grammar.findCompiledRule(compiled, "binary_expression");
	rules.castExpression = parse.grammar.findCompiledRule(compiled, "cast_expression");
	rules.unaryExpression = parse.grammar.findCompiledRule(compiled, "unary_expression");
	rules.unaryOperator = parse.grammar.findCompiledRule(compiled, "unary_operator");
	rules.postfixExpression = parse.grammar.findCompiledRule(compiled, "postfix_expression");
	rules.compoundLiteral = parse.grammar.findCompiledRule(compiled, "compound_literal");
	rules.qualifiedVariantBracedExpr = parse.grammar.findCompiledRule(compiled, "qualified_variant_braced_expr");
	rules.targetVariantExpr = parse.grammar.findCompiledRule(compiled, "target_variant_expr");
	rules.postfixSuffix = parse.grammar.findCompiledRule(compiled, "postfix_suffix");
	rules.optionalMemberSuffix = parse.grammar.findCompiledRule(compiled, "optional_member_suffix");
	rules.qualifiedMemberName = parse.grammar.findCompiledRule(compiled, "qualified_member_name");
	rules.argumentExpression = parse.grammar.findCompiledRule(compiled, "argument_expression");
	rules.typeArgument = parse.grammar.findCompiledRule(compiled, "type_argument");
	rules.concreteTypeName = parse.grammar.findCompiledRule(compiled, "concrete_type_name");
	rules.derivedTypedefTypeName = parse.grammar.findCompiledRule(compiled, "derived_typedef_type_name");
	rules.derivedTypedefArrayTypeName = parse.grammar.findCompiledRule(compiled, "derived_typedef_array_type_name");
	rules.typeCallArgument = parse.grammar.findCompiledRule(compiled, "type_call_argument");
	rules.autoTypePlaceholder = parse.grammar.findCompiledRule(compiled, "auto_type_placeholder");
	rules.primaryExpression = parse.grammar.findCompiledRule(compiled, "primary_expression");
	rules.genericSelection = parse.grammar.findCompiledRule(compiled, "generic_selection");
	rules.genericAssociation = parse.grammar.findCompiledRule(compiled, "generic_association");
	rules.compilesExpression = parse.grammar.findCompiledRule(compiled, "compiles_expression");
	cacheLambdaRuleIds(compiled, rules);
	cacheSwitchRuleIds(compiled, rules);
	rules.labeledExpression = parse.grammar.findCompiledRule(compiled, "labeled_expression");
	rules.deferStatement = parse.grammar.findCompiledRule(compiled, "defer_statement");
	rules.errorDeferPrefix = parse.grammar.findCompiledRule(compiled, "error_defer_prefix");
	rules.importDeclaration = parse.grammar.findCompiledRule(compiled, "import_declaration");
	rules.namespaceDeclaration = parse.grammar.findCompiledRule(compiled, "namespace_declaration");
	rules.usingDeclaration = parse.grammar.findCompiledRule(compiled, "using_declaration");
	rules.usingMemberField = parse.grammar.findCompiledRule(compiled, "using_member_field");
	rules.languageBlock = parse.grammar.findCompiledRule(compiled, "language_block");
	rules.languageName = parse.grammar.findCompiledRule(compiled, "language_name");
	rules.matchingBraces = parse.grammar.findCompiledRule(compiled, "matching_braces");
	rules.rawStringBody = parse.grammar.findCompiledRule(compiled, "raw_string_body");
	rules.unittestDeclaration = parse.grammar.findCompiledRule(compiled, "unittest_declaration");
	cacheComptimeRuleIds(compiled, rules);
	rules.typeExpression = parse.grammar.findCompiledRule(compiled, "type_expression");
	cacheAttributeRuleIds(compiled, rules);
	cacheLeafRuleIds(compiled, rules);
}

private void cacheLeafRuleIds(ref const parse.grammar.CompiledGrammar compiled, ref RuleIds rules) {
	rules.qualifiedIdentifier = parse.grammar.findCompiledRule(compiled, "qualified_identifier");
	rules.identifier = parse.grammar.findCompiledRule(compiled, "Identifier");
	rules.rawIdentifier = parse.grammar.findCompiledRule(compiled, "RawIdentifier");
	rules.constant = parse.grammar.findCompiledRule(compiled, "constant");
	rules.integerConstant = parse.grammar.findCompiledRule(compiled, "integer_constant");
	rules.floatingConstant = parse.grammar.findCompiledRule(compiled, "floating_constant");
	rules.characterConstant = parse.grammar.findCompiledRule(compiled, "character_constant");
	rules.predefinedConstant = parse.grammar.findCompiledRule(compiled, "predefined_constant");
	rules.stringLiterals = parse.grammar.findCompiledRule(compiled, "string_literals");
	rules.stringLiteral = parse.grammar.findCompiledRule(compiled, "string_literal");
	rules.headerAngleLiteral = parse.grammar.findCompiledRule(compiled, "header_angle_literal");
	rules.pragmaPackDirective = parse.grammar.findCompiledRule(compiled, "pragma_pack_directive");
	rules.gnuStatementExpression = parse.grammar.findCompiledRule(compiled, "gnu_statement_expression");
}

private void cacheRangeAndSliceRuleIds(ref const parse.grammar.CompiledGrammar compiled, ref RuleIds rules) {
	rules.forRangeHeader = parse.grammar.findCompiledRule(compiled, "for_range_header");
	rules.rangeIterable = parse.grammar.findCompiledRule(compiled, "range_iterable");
	rules.rangeForOp = parse.grammar.findCompiledRule(compiled, "range_for_op");
	rules.sliceSuffix = parse.grammar.findCompiledRule(compiled, "slice_suffix");
	rules.sliceRangeOp = parse.grammar.findCompiledRule(compiled, "slice_range_op");
	rules.sliceBound = parse.grammar.findCompiledRule(compiled, "slice_bound");
}

private void cacheComptimeRuleIds(ref const parse.grammar.CompiledGrammar compiled, ref RuleIds rules) {
	rules.comptimeTopItem = parse.grammar.findCompiledRule(compiled, "comptime_top_item");
	rules.comptimeIfTop = parse.grammar.findCompiledRule(compiled, "comptime_if_top");
	rules.comptimeIfTopTail = parse.grammar.findCompiledRule(compiled, "comptime_if_top_tail");
	rules.comptimeSwitchTop = parse.grammar.findCompiledRule(compiled, "comptime_switch_top");
	rules.comptimeTopSwitchArm = parse.grammar.findCompiledRule(compiled, "comptime_top_switch_arm");
	rules.comptimeLoopTop = parse.grammar.findCompiledRule(compiled, "comptime_loop_top");
	rules.comptimeTopBlock = parse.grammar.findCompiledRule(compiled, "comptime_top_block");
	rules.comptimeStatement = parse.grammar.findCompiledRule(compiled, "comptime_statement");
	rules.comptimeMemberItem = parse.grammar.findCompiledRule(compiled, "comptime_member_item");
	rules.comptimeMemberIf = parse.grammar.findCompiledRule(compiled, "comptime_member_if");
	rules.comptimeMemberIfTail = parse.grammar.findCompiledRule(compiled, "comptime_member_if_tail");
	rules.comptimeMemberSwitch = parse.grammar.findCompiledRule(compiled, "comptime_member_switch");
	rules.comptimeMemberSwitchArm = parse.grammar.findCompiledRule(compiled, "comptime_member_switch_arm");
	rules.comptimeMemberLoop = parse.grammar.findCompiledRule(compiled, "comptime_member_loop");
	rules.comptimeMemberBlock = parse.grammar.findCompiledRule(compiled, "comptime_member_block");
	rules.comptimeEnumUnionItem = parse.grammar.findCompiledRule(compiled, "comptime_enum_union_item");
	rules.comptimeEnumUnionIf = parse.grammar.findCompiledRule(compiled, "comptime_enum_union_if");
	rules.comptimeEnumUnionIfTail = parse.grammar.findCompiledRule(compiled, "comptime_enum_union_if_tail");
	rules.comptimeEnumUnionSwitch = parse.grammar.findCompiledRule(compiled, "comptime_enum_union_switch");
	rules.comptimeEnumUnionSwitchArm = parse.grammar.findCompiledRule(compiled, "comptime_enum_union_switch_arm");
	rules.comptimeEnumUnionLoop = parse.grammar.findCompiledRule(compiled, "comptime_enum_union_loop");
	rules.comptimeEnumUnionBlock = parse.grammar.findCompiledRule(compiled, "comptime_enum_union_block");
}

private void cacheSwitchRuleIds(ref const parse.grammar.CompiledGrammar compiled, ref RuleIds rules) {
	rules.switchExpression = parse.grammar.findCompiledRule(compiled, "switch_expression");
	rules.patternSwitchBody = parse.grammar.findCompiledRule(compiled, "pattern_switch_body");
	rules.patternSwitchArm = parse.grammar.findCompiledRule(compiled, "pattern_switch_arm");
	rules.switchMixedColonArm = parse.grammar.findCompiledRule(compiled, "switch_mixed_colon_arm");
	rules.switchMixedArrowLabel = parse.grammar.findCompiledRule(compiled, "switch_mixed_arrow_label");
	rules.patternSwitchArmBody = parse.grammar.findCompiledRule(compiled, "pattern_switch_arm_body");
	rules.switchPatternList = parse.grammar.findCompiledRule(compiled, "switch_pattern_list");
	rules.switchPattern = parse.grammar.findCompiledRule(compiled, "switch_pattern");
	rules.structPattern = parse.grammar.findCompiledRule(compiled, "struct_pattern");
	rules.structFieldPattern = parse.grammar.findCompiledRule(compiled, "struct_field_pattern");
	rules.variantPattern = parse.grammar.findCompiledRule(compiled, "variant_pattern");
	rules.rangePattern = parse.grammar.findCompiledRule(compiled, "range_pattern");
	rules.typePattern = parse.grammar.findCompiledRule(compiled, "type_pattern");
	rules.scalarPattern = parse.grammar.findCompiledRule(compiled, "scalar_pattern");
	rules.patternConstAtom = parse.grammar.findCompiledRule(compiled, "pattern_const_atom");
}

private void cacheLambdaRuleIds(ref const parse.grammar.CompiledGrammar compiled, ref RuleIds rules) {
	rules.lambdaExpression = parse.grammar.findCompiledRule(compiled, "lambda_expression");
	rules.lambdaCaptureList = parse.grammar.findCompiledRule(compiled, "lambda_capture_list");
	rules.lambdaCaptureItem = parse.grammar.findCompiledRule(compiled, "lambda_capture_item");
	rules.lambdaCaptureQual = parse.grammar.findCompiledRule(compiled, "lambda_capture_qual");
	rules.lambdaReturnType = parse.grammar.findCompiledRule(compiled, "lambda_return_type");
	rules.lambdaSelfName = parse.grammar.findCompiledRule(compiled, "lambda_self_name");
	rules.lambdaBody = parse.grammar.findCompiledRule(compiled, "lambda_body");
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
	rules.opSpaceship = parse.grammar.findCompiledRule(compiled, "op_spaceship");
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

	static immutable string[13] acceptCases = [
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
		// creek_labeled_blocks_and_explicit_returns
		"struct Box { int value; };\n" ~
		"int combine(int a, int b) { return a + b; }\n" ~
		"int choose(int flag, int left, int right, int *out_ptr) {\n" ~
		"	int direct = flag ? left : right;\n" ~
		"	int local = calc: { int step = direct + 1; break calc step * 3; };\n" ~
		"	int added = a: { int x = 1; break a x; } + b: { int y = 2; break b y; };\n" ~
		"	int field_from_block = mk: { struct Box b = { .value = 9 }; break mk b; }.value;\n" ~
		"	{ int temp = local; (void)temp; }\n" ~
		"	*out_ptr = added;\n" ~
		"	return field_from_block + 1;\n" ~
		"}\n",
		// creek_enum_struct_enum_union_and_prefix_arrays
		"enum struct Mode : unsigned char { Fast = 0, Safe = 1 };\n" ~
		"enum union Shape : unsigned char {\n" ~
		"	Point;\n" ~
		"	Circle(int);\n" ~
		"	Rect { int w = 1; int h = 1; };\n" ~
		"	constexpr if (sizeof(void *) == 8) { Big(long); }\n" ~
		"};\n" ~
		"int inspect_shape(Shape s) {\n" ~
		"	int[4] fixed = { 1, 2, 3, 4 };\n" ~
		"	return switch (s) {\n" ~
		"		case .Point => fixed[0];\n" ~
		"		case .Circle(r) => r;\n" ~
		"		case .Rect { .w, .h } => w * h;\n" ~
		"		case .Big(v) => (int)v;\n" ~
		"	};\n" ~
		"}\n" ~
		"Shape make_rect(void) { return Shape::Rect { .w = 3, .h = 4 }; }\n" ~
		"constexpr type Slice(constexpr type Element) { return struct { Element *data; unsigned long length; }; }\n",
		// creek_labeled_loops_and_error_defer
		"int loop_forms(int count, const int *items, int target) {\n" ~
		"	int found = -1;\n" ~
		"	outer: for (int r = 0; r < 3; ++r) {\n" ~
		"		for (int c = 0; c < 3; ++c) {\n" ~
		"			if (r == 1 && c == 2) { found = r * 10 + c; break outer; }\n" ~
		"			if (c == 0) continue outer;\n" ~
		"		}\n" ~
		"	}\n" ~
		"	int early = block: { if (count < 0) break block -1; break block count + 1; };\n" ~
		"	return found + early;\n" ~
		"}\n",
		// creek_defer_and_error_defer_statements
		"void close_fd(int fd); void unlock_all(void); void log_err(int e);\n" ~
		"int read_resource(int fd) { defer close_fd(fd); error defer { unlock_all(); } error defer (auto e) { log_err(e); } if (fd < 0) return -1; return 0; }\n",
		// creek_constexpr_and_generics
		"constexpr int fib(int n) { return n <= 1 ? n : fib(n - 1) + fib(n - 2); }\n" ~
		"constexpr int table_size = fib(8);\n" ~
		"int buffer[constexpr fib(6)];\n" ~
		"constexpr type Vec(constexpr type Element) { return struct { Element *data; unsigned long length; }; }\n" ~
		"constexpr type IntPtr = type(int *);\n" ~
		"T pick_max(constexpr type T, T left, T right) { constexpr if (sizeof(T) >= 4) { return left > right ? left : right; } else { return left; } }\n" ~
		"constexpr if (sizeof(void *) == 8) { typedef long word_t; } else { typedef int word_t; }\n" ~
		"void use_generics(void) { Vec(int) numbers = {}; int best = pick_max(int, 10, 20); constexpr for (int i = 0; i < 3; i++) { best += i; } int computed = constexpr { int acc = 1; return acc + 2; }; (void)numbers; (void)best; (void)computed; }\n",
		// creek_namespaces_using_import_language_and_unittest
		"export import \"std/math.doir\" as doir_math;\n" ~
		"import <stdio.h> as stdio;\n" ~
		"namespace engine::math { struct [[creek::cxx::class]] Vec2 { float x; float y; }; [[creek::cxx::method(Vec2)]] float dot(const Vec2 *self, const Vec2 *other) { return self->x * other->x + self->y * other->y; } }\n" ~
		"namespace em = engine::math;\n" ~
		"using engine::math::Vec2;\n" ~
		"constexpr type Scalar = float;\n" ~
		"language \"doir\" { export answer : std.i32 = 42 }\n" ~
		"unittest \"dot product\" { Vec2 u = { .x = 1.0f, .y = 2.0f }; (void)u; }\n" ~
		"float run_math(void) { Vec2 u = { .x = 1.0f, .y = 2.0f }; Vec2 v = { .x = 3.0f, .y = 4.0f }; Scalar direct = em::dot(&u, &v); Scalar ufcs = u.em::dot(&v); return direct + ufcs + doir_math::sin(0.0f); }\n",
		// strict_c23_underscore_aliases
		"_Namespace util { constexpr int limit = 4; }\n" ~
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
		"struct FlexPacket { int tag : 4; int : 0; constexpr if (sizeof(void *) == 8) { long payload; } else { int payload; } unsigned char data[]; };\n" ~
		"int classify(int code) { switch (code) { case 0: [[fallthrough]]; case 1: return 10; default: return 0; } }\n",
		// creek_or_error_binding_and_language_strings
		"language \"doir\" { // braces inside comments } { and strings \"}\" stay balanced\n msg : std.null_terminated_string = \"literal } { braces\" }\n" ~
		"enum Flag : int { OFF = 0, ON = 1 };\n" ~
		"int or_demo(int *p, int *fb) {\n" ~
		"	int *q = p or fb;\n" ~
		"	int *r = q or (auto e) { (void)e; return -1; };\n" ~
		"	int deep = (((((((((1 + 2) * 3) - 4) / 5) << 1) & 0xff) | 1) ^ 2));\n" ~
		"	return *r + deep;\n" ~
		"}\n",
		// creek_constexpr_switch_and_bare_type_args
		"struct Tag { int x; };\n" ~
		"constexpr type Wider = constexpr switch (sizeof(void *)) {\n" ~
		"	case 8 => long;\n" ~
		"	default => int;\n" ~
		"};\n" ~
		"constexpr switch (sizeof(int)) {\n" ~
		"	case 4 => int g_word = 4;\n" ~
		"	default => { int g_word = 2; }\n" ~
		"}\n" ~
		"int inspect(constexpr type T) { return (int)sizeof(T); }\n" ~
		"int mandatory_semi_demo(int *p) {\n" ~
		"	int a = inspect(Tag *) + inspect(const Tag) + inspect(Tag[4]);\n" ~
		"	*p = a;\n" ~
		"	int v = block: {\n" ~
		"		if (a > 0)\n" ~
		"			break block -1;\n" ~
		"		break block a + 1;\n" ~
		"	};\n" ~
		"	return v;\n" ~
		"}\n" ~
		"language \"c\" \"\"\"int f() { return '}'; }\"\"\"\n" ~
		"const char *g_raw1 = \"\"\"hello \"world\" \\n\"\"\";\n" ~
		"const char *g_raw2 = \"\"\"\"has \"\"\" triple\"\"\"\";\n" ~
		"const char *g_raw3 = \"\"\"ends with quote\"\"\"\";\n",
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

	auto sumParsed = parseDocument(grammar, "int f(void) { return a: { int x = 1; break a x; } + b: { int y = 2; break b y; }; }");
	scope(exit) parse.vm.free(sumParsed);
	assert(sumParsed.ok, "labeled block expression sum parses");
	assert(countCstRule(sumParsed.tree.store, sumParsed.tree.root, grammar.rules.blockExpression) == 3, "three nested block expressions");
	assert(countCstRule(sumParsed.tree.store, sumParsed.tree.root, grammar.rules.labeledExpression) == 2, "two labeled block expressions");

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

@system unittest {
	// Declarative `@fixit` rules in `creek.peg` pass `parse.fixit.verifyFixits` and cut/recovery keeps parsing after statement errors.
	parse.grammar.Grammar builder;
	scope(exit) parse.grammar.free(builder);
	auto loaded = parse.peg.parsePegInto(builder, creekPegSource);
	scope(exit) parse.peg.free(loaded);
	assert(loaded.ok, "creek.peg loads cleanly for fixit verification");
	assert(loaded.fixitsLoaded >= 5, "creek.peg defines declarative @fixit rules");
	auto compiled = parse.grammar.compileGrammar(builder);
	scope(exit) parse.grammar.free(compiled);
	assert(compiled.ok, "creek.peg compiles cleanly");
	auto table = parse.fixit.compileFixits(compiled, builder.fixits);
	scope(exit) parse.fixit.free(table);
	assert(table.ok, "creek.peg @fixit table compiles cleanly");
	auto report = parse.fixit.verifyFixits(compiled, builder.fixits, table);
	scope(exit) parse.fixit.free(report);
	assert(report.ok, "every creek.peg @fixit passes self-verification");
	assert(report.examplesVerified >= 5, "all five Creek @fixit rules verified");

	CreekGrammar grammar;
	scope(exit) free(grammar);
	assert(loadGrammar(grammar, creek.driver.Dialect.creek), "creek grammar with fixits loads");
	assert(grammar.hasFixits, "creek grammar attaches compiled fixits");

	auto badClass = parseDocument(grammar, "class Box { int value; };");
	scope(exit) parse.vm.free(badClass);
	assert(!badClass.ok, "class syntax fails with diagnostic");
	const classDiags = parse.cst.diagnosticsOf(badClass.tree.store, badClass.tree.root);
	assert(classDiags.length == 1, "CK001 emits one diagnostic");
	const classInfo = ecrs.context.getComponent!(parse.cst.DiagnosticInfo)(badClass.tree.store, classDiags[0]);
	assert(fp.string.equal(classInfo.code, "CK001"), "CK001 code matches");
	assert(fp.dynarray.size(classInfo.fixes) >= 1, "CK001 attaches quick-fix");

	auto recovered = parseDocument(grammar, "int f(void) { if (x; int y = 2; return y; }");
	scope(exit) parse.vm.free(recovered);
	assert(!recovered.ok, "malformed if reports syntax error");
	assert(countCstRule(recovered.tree.store, recovered.tree.root, grammar.rules.jumpStatement) == 1, "recovery preserves following return statement");
}
