/// C23 preprocessor `#if` / `#elif` integer constant expression evaluator (`PP-C23`).
/// Evaluates already-expanded integer constant expressions supporting full C23 operator precedence, signed/unsigned 64-bit arithmetic, binary/octal/decimal/hex literals with `'` digit separators, character constants, and C23 `true`/`false`.
module creek.preprocess_expr;

static import fp.string.ascii;

@nogc nothrow:


// --- public types and constants ----------------------------------------------

/// Maximum recursion depth permitted while evaluating a `#if` constant expression.
enum size_t maxExprDepth = 64;

/// Result of evaluating one `#if` / `#elif` constant expression.
struct ExprResult {
	long signedValue = 0; /// Evaluated 64-bit value (reinterpreted as unsigned when `isUnsigned` is true).
	bool isUnsigned = false; /// True when the C23 type of the result is `uintmax_t`.
	bool ok = false; /// True when the expression parsed and evaluated without syntax or divide-by-zero errors.
}


// --- evaluation --------------------------------------------------------------

/// Evaluates an already macro-expanded C23 `#if` constant expression `text`.
/// Remaining bare identifiers evaluate to `0` per ISO C23 §6.10.1 (`true` evaluates to `1`, `false` to `0`).
///
/// Params:
///   text = Macro-expanded `#if` expression slice.
///
/// Returns: `ExprResult` with `ok == true` on valid expressions, or `ok == false` on malformed input or overflow depth.
///
/// Examples:
/// ---
/// immutable evaluated = evaluateIfExpression("1 + 2 * 3 == 7 && (0x10 >> 2) == 4");
/// assert(evaluated.ok);
/// assert(evaluated.signedValue == 1);
/// ---
ExprResult evaluateIfExpression(const(char)[] text) {
	ExprParser parser;
	parser.source = text;
	parser.cursor = 0;
	parser.failed = false;

	immutable value = parseConditional(parser, 0);
	skipSpaces(parser);
	if (parser.failed || parser.cursor < parser.source.length)
		return ExprResult.init;
	return ExprResult(value.value, value.isUnsigned, true);
}


// --- helpers -----------------------------------------------------------------

private struct EvalValue {
	long value = 0;
	bool isUnsigned = false;
}

private struct ExprParser {
	const(char)[] source;
	size_t cursor = 0;
	bool failed = false;
}

private void skipSpaces(ref ExprParser parser) @safe {
	while (parser.cursor < parser.source.length) {
		immutable byteChar = parser.source[parser.cursor];
		if (byteChar == ' ' || byteChar == '\t' || byteChar == '\v' || byteChar == '\f' || byteChar == '\r' || byteChar == '\n')
			++parser.cursor;
		else
			break;
	}
}

private bool matchExact(ref ExprParser parser, const(char)[] literal) @safe {
	skipSpaces(parser);
	if (parser.cursor + literal.length > parser.source.length) return false;
	if (parser.source[parser.cursor .. parser.cursor + literal.length] != literal) return false;
	parser.cursor += literal.length;
	return true;
}

private bool matchSingle(ref ExprParser parser, char target, char forbiddenNext = '\0') @safe {
	skipSpaces(parser);
	if (parser.cursor >= parser.source.length || parser.source[parser.cursor] != target) return false;
	if (forbiddenNext != '\0' && parser.cursor + 1 < parser.source.length && parser.source[parser.cursor + 1] == forbiddenNext)
		return false;
	++parser.cursor;
	return true;
}

private bool isTruthy(EvalValue value) @safe {
	return value.value != 0;
}

// bounded: `maxExprDepth`, conditional expression nesting
private EvalValue parseConditional(ref ExprParser parser, size_t depth) {
	if (depth >= maxExprDepth) {
		parser.failed = true;
		return EvalValue.init;
	}
	immutable condition = parseLogicalOr(parser, depth + 1);
	if (parser.failed) return EvalValue.init;
	if (!matchSingle(parser, '?')) return condition;

	immutable thenValue = parseConditional(parser, depth + 1);
	if (!matchSingle(parser, ':')) {
		parser.failed = true;
		return EvalValue.init;
	}
	immutable elseValue = parseConditional(parser, depth + 1);
	if (parser.failed) return EvalValue.init;
	immutable unsignedResult = thenValue.isUnsigned || elseValue.isUnsigned;
	return EvalValue(isTruthy(condition) ? thenValue.value : elseValue.value, unsignedResult);
}

// bounded: `maxExprDepth`, expression precedence nesting
private EvalValue parseLogicalOr(ref ExprParser parser, size_t depth) {
	auto left = parseLogicalAnd(parser, depth);
	while (!parser.failed && matchExact(parser, "||")) {
		immutable right = parseLogicalAnd(parser, depth);
		left = EvalValue((isTruthy(left) || isTruthy(right)) ? 1 : 0, false);
	}
	return left;
}

// bounded: `maxExprDepth`, expression precedence nesting
private EvalValue parseLogicalAnd(ref ExprParser parser, size_t depth) {
	auto left = parseBitOr(parser, depth);
	while (!parser.failed && matchExact(parser, "&&")) {
		immutable right = parseBitOr(parser, depth);
		left = EvalValue((isTruthy(left) && isTruthy(right)) ? 1 : 0, false);
	}
	return left;
}

// bounded: `maxExprDepth`, expression precedence nesting
private EvalValue parseBitOr(ref ExprParser parser, size_t depth) {
	auto left = parseBitXor(parser, depth);
	while (!parser.failed && matchSingle(parser, '|', '|')) {
		immutable right = parseBitXor(parser, depth);
		left = EvalValue(left.value | right.value, left.isUnsigned || right.isUnsigned);
	}
	return left;
}

// bounded: `maxExprDepth`, expression precedence nesting
private EvalValue parseBitXor(ref ExprParser parser, size_t depth) {
	auto left = parseBitAnd(parser, depth);
	while (!parser.failed && matchSingle(parser, '^')) {
		immutable right = parseBitAnd(parser, depth);
		left = EvalValue(left.value ^ right.value, left.isUnsigned || right.isUnsigned);
	}
	return left;
}

// bounded: `maxExprDepth`, expression precedence nesting
private EvalValue parseBitAnd(ref ExprParser parser, size_t depth) {
	auto left = parseEquality(parser, depth);
	while (!parser.failed && matchSingle(parser, '&', '&')) {
		immutable right = parseEquality(parser, depth);
		left = EvalValue(left.value & right.value, left.isUnsigned || right.isUnsigned);
	}
	return left;
}

// bounded: `maxExprDepth`, expression precedence nesting
private EvalValue parseEquality(ref ExprParser parser, size_t depth) {
	auto left = parseRelational(parser, depth);
	while (!parser.failed) {
		if (matchExact(parser, "==")) {
			immutable right = parseRelational(parser, depth);
			left = EvalValue(left.value == right.value ? 1 : 0, false);
		} else if (matchExact(parser, "!=")) {
			immutable right = parseRelational(parser, depth);
			left = EvalValue(left.value != right.value ? 1 : 0, false);
		} else {
			break;
		}
	}
	return left;
}

// bounded: `maxExprDepth`, expression precedence nesting
private EvalValue parseRelational(ref ExprParser parser, size_t depth) {
	auto left = parseShift(parser, depth);
	while (!parser.failed) {
		int operatorKind = 0;
		if (matchExact(parser, "<=")) operatorKind = 1;
		else if (matchExact(parser, ">=")) operatorKind = 2;
		else if (matchSingle(parser, '<', '<')) operatorKind = 3;
		else if (matchSingle(parser, '>', '>')) operatorKind = 4;
		else break;

		immutable right = parseShift(parser, depth);
		immutable unsignedCmp = left.isUnsigned || right.isUnsigned;
		bool matched = false;
		if (unsignedCmp) {
			immutable uLeft = cast(ulong) left.value;
			immutable uRight = cast(ulong) right.value;
			matched = (operatorKind == 1) ? (uLeft <= uRight) : (operatorKind == 2) ? (uLeft >= uRight) : (operatorKind == 3) ? (uLeft < uRight) : (uLeft > uRight);
		} else {
			matched = (operatorKind == 1) ? (left.value <= right.value) : (operatorKind == 2) ? (left.value >= right.value) : (operatorKind == 3) ? (left.value < right.value) : (left.value > right.value);
		}
		left = EvalValue(matched ? 1 : 0, false);
	}
	return left;
}

// bounded: `maxExprDepth`, expression precedence nesting
private EvalValue parseShift(ref ExprParser parser, size_t depth) {
	auto left = parseAdditive(parser, depth);
	while (!parser.failed) {
		if (matchExact(parser, "<<")) {
			immutable right = parseAdditive(parser, depth);
			immutable shift = cast(uint) (right.value & 63);
			left = EvalValue(cast(long) (cast(ulong) left.value << shift), left.isUnsigned);
		} else if (matchExact(parser, ">>")) {
			immutable right = parseAdditive(parser, depth);
			immutable shift = cast(uint) (right.value & 63);
			if (left.isUnsigned)
				left = EvalValue(cast(long) (cast(ulong) left.value >> shift), true);
			else
				left = EvalValue(left.value >> shift, false);
		} else {
			break;
		}
	}
	return left;
}

// bounded: `maxExprDepth`, expression precedence nesting
private EvalValue parseAdditive(ref ExprParser parser, size_t depth) {
	auto left = parseMultiplicative(parser, depth);
	while (!parser.failed) {
		if (matchSingle(parser, '+')) {
			immutable right = parseMultiplicative(parser, depth);
			left = EvalValue(cast(long) (cast(ulong) left.value + cast(ulong) right.value), left.isUnsigned || right.isUnsigned);
		} else if (matchSingle(parser, '-')) {
			immutable right = parseMultiplicative(parser, depth);
			left = EvalValue(cast(long) (cast(ulong) left.value - cast(ulong) right.value), left.isUnsigned || right.isUnsigned);
		} else {
			break;
		}
	}
	return left;
}

// bounded: `maxExprDepth`, expression precedence nesting
private EvalValue parseMultiplicative(ref ExprParser parser, size_t depth) {
	auto left = parseUnary(parser, depth);
	while (!parser.failed) {
		if (matchSingle(parser, '*')) {
			immutable right = parseUnary(parser, depth);
			left = EvalValue(cast(long) (cast(ulong) left.value * cast(ulong) right.value), left.isUnsigned || right.isUnsigned);
		} else if (matchSingle(parser, '/')) {
			immutable right = parseUnary(parser, depth);
			if (right.value == 0) {
				parser.failed = true;
				return EvalValue.init;
			}
			immutable unsignedDiv = left.isUnsigned || right.isUnsigned;
			immutable minOverflow = left.value == long.min && right.value == -1;
			immutable signedQuotient = minOverflow ? long.min : left.value / right.value;
			immutable quotient = unsignedDiv ? cast(long) (cast(ulong) left.value / cast(ulong) right.value) : signedQuotient;
			left = EvalValue(quotient, unsignedDiv);
		} else if (matchSingle(parser, '%')) {
			immutable right = parseUnary(parser, depth);
			if (right.value == 0) {
				parser.failed = true;
				return EvalValue.init;
			}
			immutable unsignedRem = left.isUnsigned || right.isUnsigned;
			immutable minOverflow = left.value == long.min && right.value == -1;
			immutable signedRemainder = minOverflow ? 0 : left.value % right.value;
			immutable remainder = unsignedRem ? cast(long) (cast(ulong) left.value % cast(ulong) right.value) : signedRemainder;
			left = EvalValue(remainder, unsignedRem);
		} else {
			break;
		}
	}
	return left;
}

// bounded: `maxExprDepth`, unary operator nesting
private EvalValue parseUnary(ref ExprParser parser, size_t depth) {
	if (depth >= maxExprDepth) {
		parser.failed = true;
		return EvalValue.init;
	}
	skipSpaces(parser);
	if (matchSingle(parser, '+')) return parseUnary(parser, depth + 1);
	if (matchSingle(parser, '-')) {
		immutable operand = parseUnary(parser, depth + 1);
		return EvalValue(cast(long) (0UL - cast(ulong) operand.value), operand.isUnsigned);
	}
	if (matchSingle(parser, '~')) {
		immutable operand = parseUnary(parser, depth + 1);
		return EvalValue(~operand.value, operand.isUnsigned);
	}
	if (matchSingle(parser, '!')) {
		immutable operand = parseUnary(parser, depth + 1);
		return EvalValue(isTruthy(operand) ? 0 : 1, false);
	}
	return parsePrimary(parser, depth);
}

// bounded: `maxExprDepth`, parenthesized expression nesting
private EvalValue parsePrimary(ref ExprParser parser, size_t depth) {
	skipSpaces(parser);
	if (parser.cursor >= parser.source.length) {
		parser.failed = true;
		return EvalValue.init;
	}
	if (matchSingle(parser, '(')) {
		immutable inner = parseConditional(parser, depth + 1);
		if (!matchSingle(parser, ')')) {
			parser.failed = true;
			return EvalValue.init;
		}
		return inner;
	}
	immutable current = parser.source[parser.cursor];
	if (fp.string.ascii.isDigit(current)) return parseIntegerLiteral(parser);
	if (current == '\'') return parseCharLiteral(parser);
	if (fp.string.ascii.isLetter(current) || current == '_') return parseIdentifierOrPrefixedChar(parser);
	parser.failed = true;
	return EvalValue.init;
}

private EvalValue parseIntegerLiteral(ref ExprParser parser) @safe {
	ulong accumulator = 0;
	uint radix = 10;
	if (parser.source[parser.cursor] == '0' && parser.cursor + 1 < parser.source.length) {
		immutable next = parser.source[parser.cursor + 1];
		if (next == 'x' || next == 'X') {
			radix = 16;
			parser.cursor += 2;
		} else if (next == 'b' || next == 'B') {
			radix = 2;
			parser.cursor += 2;
		} else if (next >= '0' && next <= '7') {
			radix = 8;
		}
	}
	while (parser.cursor < parser.source.length) {
		immutable digitChar = parser.source[parser.cursor];
		if (digitChar == '\'') {
			++parser.cursor;
			continue;
		}
		uint digit = 255;
		if (digitChar >= '0' && digitChar <= '9') digit = cast(uint) (digitChar - '0');
		else if (digitChar >= 'a' && digitChar <= 'f') digit = cast(uint) (10 + digitChar - 'a');
		else if (digitChar >= 'A' && digitChar <= 'F') digit = cast(uint) (10 + digitChar - 'A');
		if (digit >= radix) break;
		accumulator = accumulator * radix + digit;
		++parser.cursor;
	}
	bool isUnsigned = false;
	while (parser.cursor < parser.source.length) {
		immutable suffix = parser.source[parser.cursor];
		if (suffix == 'u' || suffix == 'U') {
			isUnsigned = true;
			++parser.cursor;
		} else if (suffix == 'l' || suffix == 'L' || suffix == 'w' || suffix == 'W' || suffix == 'b' || suffix == 'B') {
			++parser.cursor;
		} else {
			break;
		}
	}
	return EvalValue(cast(long) accumulator, isUnsigned);
}

private EvalValue parseCharLiteral(ref ExprParser parser) {
	++parser.cursor;
	long value = 0;
	if (parser.cursor >= parser.source.length) {
		parser.failed = true;
		return EvalValue.init;
	}
	if (parser.source[parser.cursor] == '\\') {
		++parser.cursor;
		if (parser.cursor >= parser.source.length) {
			parser.failed = true;
			return EvalValue.init;
		}
		value = decodeCharEscape(parser);
	} else {
		value = cast(ubyte) parser.source[parser.cursor++];
	}
	while (parser.cursor < parser.source.length && parser.source[parser.cursor] != '\'')
		++parser.cursor;
	if (parser.cursor >= parser.source.length) {
		parser.failed = true;
		return EvalValue.init;
	}
	++parser.cursor;
	return EvalValue(value, false);
}

private long decodeCharEscape(ref ExprParser parser) {
	immutable escaped = parser.source[parser.cursor++];
	switch (escaped) {
		case 'n':
			return '\n';
		case 'r':
			return '\r';
		case 't':
			return '\t';
		case 'v':
			return '\v';
		case 'f':
			return '\f';
		case 'a':
			return '\a';
		case 'b':
			return '\b';
		case '\\':
			return '\\';
		case '\'':
			return '\'';
		case '"':
			return '"';
		case 'x':
			long hexVal = 0;
			while (parser.cursor < parser.source.length && fp.string.ascii.isHexDigit(parser.source[parser.cursor])) {
				immutable byteChar = parser.source[parser.cursor++];
				immutable digit = byteChar <= '9' ? byteChar - '0' : (byteChar <= 'F' ? 10 + byteChar - 'A' : 10 + byteChar - 'a');
				hexVal = (hexVal << 4) | digit;
			}
			return hexVal;
		default:
			if (escaped >= '0' && escaped <= '7') {
				long octVal = escaped - '0';
				foreach (_; 0 .. 2) {
					if (parser.cursor < parser.source.length && parser.source[parser.cursor] >= '0' && parser.source[parser.cursor] <= '7')
						octVal = (octVal << 3) | (parser.source[parser.cursor++] - '0');
				}
				return octVal;
			}
			return cast(ubyte) escaped;
	}
}

private EvalValue parseIdentifierOrPrefixedChar(ref ExprParser parser) {
	immutable start = parser.cursor;
	while (parser.cursor < parser.source.length) {
		immutable byteChar = parser.source[parser.cursor];
		if (fp.string.ascii.isLetter(byteChar) || fp.string.ascii.isDigit(byteChar) || byteChar == '_')
			++parser.cursor;
		else
			break;
	}
	const word = parser.source[start .. parser.cursor];
	if ((word == "L" || word == "u" || word == "U" || word == "u8") && parser.cursor < parser.source.length && parser.source[parser.cursor] == '\'')
		return parseCharLiteral(parser);
	if (word == "true") return EvalValue(1, false);
	return EvalValue(0, false);
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Precedence, ternary, bitwise, shift, unsigned comparisons, character literals, and C23 literals evaluate accurately.
	assert(evaluateIfExpression("1 + 2 * 3").signedValue == 7, "multiplication binds tighter than addition");
	assert(evaluateIfExpression("(1 + 2) * 3").signedValue == 9, "parentheses override precedence");
	assert(evaluateIfExpression("0b1010'0101 == 0xA5").signedValue == 1, "binary and hex literals with separators match");
	assert(evaluateIfExpression("202311L >= 202311L && true && !false").signedValue == 1, "C23 version check succeeds");
	assert(evaluateIfExpression("-1 < 0").signedValue == 1, "signed negative comparison");
	assert(evaluateIfExpression("-1 < 0U").signedValue == 0, "unsigned promotion compares as uintmax_t");
	assert(evaluateIfExpression("UNKNOWN_IDENT ? 10 : 20").signedValue == 20, "undefined identifier evaluates to 0");
	assert(evaluateIfExpression("'A' == 65 && '\\n' == 10").signedValue == 1, "character literals evaluate");
	assert(!evaluateIfExpression("1 / 0").ok, "division by zero fails cleanly");
	assert(!evaluateIfExpression("1 + * 2").ok, "syntax error fails cleanly");
}
