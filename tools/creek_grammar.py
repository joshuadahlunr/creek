#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["pe>=0.6"]
# ///
"""Loads `creek.peg` into a memoized `pe` parser and optionally parses source files from the command line.

Usage: uv run tools/creek_grammar.py [--start translation_unit|preprocessing_file] [file...]
"""

import argparse
import pathlib
import sys

import pe
import pe.actions

ROOT = pathlib.Path(__file__).resolve().parent.parent
GRAMMAR = ROOT / "creek.peg"


class Node:
	"""A PEG parse tree node covering `source[pos:end]`."""

	__slots__ = ("name", "pos", "end", "nodes")

	def __init__(self, name, pos, end, nodes):
		"""Initializes a parse tree node with its rule `name`, source span, and child `nodes`."""
		self.name = name
		self.pos = pos
		self.end = end
		self.nodes = nodes

	def child(self, name):
		"""Returns the first child node named `name`, or None."""
		return next((node for node in self.nodes if node.name == name), None)

	def children(self, name):
		"""Returns every child node named `name`, in source order."""
		return [node for node in self.nodes if node.name == name]


class BuildNode(pe.actions.Action):
	"""The `pe` action that wraps each rule match in a `Node`."""

	__slots__ = ()

	def __init__(self, name):
		"""Records the rule `name` that this action constructs nodes for."""
		self.arg = name

	def __call__(self, source, pos, end, matched, kwargs):
		"""Constructs a `Node` from the matched span and child values."""
		return (Node(self.arg, pos, end, list(matched)),), None


def load(path=GRAMMAR, start=None):
	"""Compiles `creek.peg` (or `path`) into a packrat-memoized `pe` parser starting at `start`."""
	text = pathlib.Path(path).read_text(encoding="utf-8")
	compiled = pe.compile(text, ignore=None, flags=pe.NONE).grammar
	definitions = dict(compiled.definitions)
	entry = start if start is not None else compiled.start
	if entry not in definitions:
		raise pe.GrammarError(f"unknown start rule: {entry}")
	actions = {name: BuildNode(name) for name in definitions}
	grammar = pe.Grammar(definitions, actions=actions, start=entry)
	return pe.compile(grammar, ignore=None, flags=pe.MEMOIZE)


def parse_text(parser, source):
	"""Parses `source` with `parser` and returns the root `Node`, or None when matching fails."""
	try:
		match = parser.match(source)
	except pe.ParseError:
		return None
	if match is None:
		return None
	return match.value()


def main():
	"""Compiles `creek.peg` and checks every file passed on the command line."""
	argument_parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
	argument_parser.add_argument("--grammar", default=str(GRAMMAR), help="path to the PEG grammar file")
	argument_parser.add_argument("--start", default=None, help="start rule name (default: translation_unit)")
	argument_parser.add_argument("files", nargs="*", help="source files to parse")
	arguments = argument_parser.parse_args()

	parser = load(arguments.grammar, start=arguments.start)
	if not arguments.files:
		print(f"{arguments.grammar}: compiled ok")
		return 0

	failed = 0
	for file_path in arguments.files:
		source = pathlib.Path(file_path).read_text(encoding="utf-8")
		if parse_text(parser, source) is None:
			print(f"{file_path}: FAIL", file=sys.stderr)
			failed += 1
		else:
			print(f"{file_path}: ok")
	return 1 if failed else 0


if __name__ == "__main__":
	sys.exit(main())
