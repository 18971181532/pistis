"""Lexer and recursive-descent parser for the surface language.

The grammar is whitespace-insensitive (comments run from ``--`` to the end of
the line); every construct is introduced by a keyword or a symbol so newlines
never carry meaning.
"""

from __future__ import annotations

from dataclasses import dataclass

from .errors import ParseError
from .syntax import (
    DataDecl,
    DefDecl,
    SApp,
    SEq,
    SJ,
    SLam,
    SName,
    SPi,
    SRefl,
    SType,
    Surface,
    Program,
)

RESERVED = ("data", "where", "def", "fun", "Type", "Eq", "refl", "J")


@dataclass(frozen=True)
class Token:
    kind: str
    text: str
    line: int
    column: int


def tokenize(text, source="<text>"):
    """Turn source text into a list of tokens ending with EOF."""
    tokens = []
    index = 0
    line = 1
    column = 1
    length = len(text)

    def advance(count=1):
        nonlocal index, line, column
        for _ in range(count):
            if text[index] == "\n":
                line += 1
                column = 1
            else:
                column += 1
            index += 1

    while index < length:
        ch = text[index]
        if ch in " \t\r\n":
            advance()
            continue
        if ch == "-" and index + 1 < length and text[index + 1] == "-":
            while index < length and text[index] != "\n":
                advance()
            continue
        start_line, start_column = line, column
        if ch.isalpha() or ch == "_":
            start = index
            while index < length and (text[index].isalnum() or text[index] in "_'"):
                advance()
            word = text[start:index]
            kind = word if word in RESERVED else "IDENT"
            tokens.append(Token(kind, word, start_line, start_column))
            continue
        if ch.isdigit():
            start = index
            while index < length and text[index].isdigit():
                advance()
            tokens.append(Token("NUMBER", text[start:index], start_line, start_column))
            continue
        two = text[index : index + 2]
        if two in ("->", "=>", ":="):
            advance(2)
            kinds = {"->": "ARROW", "=>": "DARROW", ":=": "ASSIGN"}
            tokens.append(Token(kinds[two], two, start_line, start_column))
            continue
        if ch == ":":
            advance()
            tokens.append(Token("COLON", ":", start_line, start_column))
            continue
        if ch == "(":
            advance()
            tokens.append(Token("LPAREN", "(", start_line, start_column))
            continue
        if ch == ")":
            advance()
            tokens.append(Token("RPAREN", ")", start_line, start_column))
            continue
        if ch == "|":
            advance()
            tokens.append(Token("PIPE", "|", start_line, start_column))
            continue
        raise ParseError("unexpected character %r" % ch, start_line, start_column, source)
    tokens.append(Token("EOF", "", line, column))
    return tokens


def _describe(token):
    if token.kind == "EOF":
        return "end of input"
    return "'%s'" % token.text


class Parser:
    def __init__(self, text, source="<text>"):
        self.source = source
        self.tokens = tokenize(text, source)
        self.position = 0

    # -- token helpers -----------------------------------------------------

    def peek(self, offset=0):
        index = min(self.position + offset, len(self.tokens) - 1)
        return self.tokens[index]

    def advance(self):
        token = self.tokens[self.position]
        if token.kind != "EOF":
            self.position += 1
        return token

    def error(self, message, token=None):
        token = token if token is not None else self.peek()
        raise ParseError(message, token.line, token.column, self.source)

    def at(self, kind):
        return self.peek().kind == kind

    def take(self, kind):
        if self.at(kind):
            return self.advance()
        return None

    def expect(self, kind, what):
        token = self.peek()
        if token.kind != kind:
            self.error("expected %s, but found %s" % (what, _describe(token)), token)
        return self.advance()

    def name(self, what):
        token = self.peek()
        if token.kind != "IDENT":
            self.error("expected %s, but found %s" % (what, _describe(token)), token)
        return self.advance().text

    # -- declarations ------------------------------------------------------

    def parse_program(self) -> Program:
        decls = []
        while not self.at("EOF"):
            if self.at("data"):
                decls.append(self.parse_data())
            elif self.at("def"):
                decls.append(self.parse_def())
            else:
                token = self.peek()
                self.error(
                    "expected 'data' or 'def' at the start of a declaration, but found %s"
                    % _describe(token),
                    token,
                )
        return Program(tuple(decls))

    def parse_data(self) -> DataDecl:
        start = self.expect("data", "'data'")
        name = self.name("a data type name")
        if name == "_":
            self.error("'_' cannot be used as a data type name", self.tokens[self.position - 1])
        params = []
        while self.at("LPAREN"):
            self.advance()
            param = self.name("a parameter name")
            if param == "_":
                self.error("'_' cannot be used as a parameter name", self.tokens[self.position - 1])
            self.expect("COLON", "':' after the parameter name '%s'" % param)
            param_type = self.parse_expr()
            self.expect("RPAREN", "')' after the type of parameter '%s'" % param)
            params.append((param, param_type))
        self.expect(
            "COLON",
            "':' after the header of data type '%s'" % name,
        )
        sort_token = self.peek()
        if sort_token.kind != "Type":
            self.error(
                "the sort of data type '%s' must be written 'Type 0', but found %s"
                % (name, _describe(sort_token)),
                sort_token,
            )
        self.advance()
        level = 0
        if self.at("NUMBER"):
            level = int(self.advance().text)
        self.expect("where", "'where' after the header of data type '%s'" % name)
        ctors = []
        while self.at("PIPE"):
            self.advance()
            ctor = self.name("a constructor name")
            if ctor == "_":
                self.error("'_' cannot be used as a constructor name", self.tokens[self.position - 1])
            self.expect("COLON", "':' after the constructor name '%s'" % ctor)
            ctor_type = self.parse_expr()
            ctors.append((ctor, ctor_type))
        return DataDecl(name, tuple(params), level, tuple(ctors), start.line)

    def parse_def(self) -> DefDecl:
        start = self.expect("def", "'def'")
        name = self.name("a definition name")
        if name == "_":
            self.error("'_' cannot be used as a definition name", self.tokens[self.position - 1])
        binders = []
        while self.at("LPAREN"):
            self.advance()
            binder = self.name("a binder name")
            self.expect("COLON", "':' after the binder name '%s'" % binder)
            binder_type = self.parse_expr()
            self.expect("RPAREN", "')' after the type of binder '%s'" % binder)
            binders.append((binder, binder_type))
        self.expect("COLON", "':' before the type of definition '%s'" % name)
        result = self.parse_expr()
        self.expect("ASSIGN", "':=' after the type of definition '%s'" % name)
        body = self.parse_expr()
        for binder, binder_type in reversed(binders):
            result = SPi(binder, binder_type, result)
            body = SLam(binder, body)
        return DefDecl(name, result, body, start.line)

    # -- expressions -------------------------------------------------------

    def parse_expr(self) -> Surface:
        if self.at("fun"):
            return self.parse_lambda()
        return self.parse_pi()

    def parse_lambda(self) -> Surface:
        self.advance()  # fun
        names = []
        while self.at("IDENT"):
            names.append(self.advance().text)
        if not names:
            token = self.peek()
            self.error("expected at least one binder name after 'fun', but found %s" % _describe(token), token)
        self.expect("DARROW", "'=>' after the binders of a function")
        body = self.parse_expr()
        for binder in reversed(names):
            body = SLam(binder, body)
        return body

    def parse_pi(self) -> Surface:
        if (
            self.at("LPAREN")
            and self.peek(1).kind == "IDENT"
            and self.peek(2).kind == "COLON"
        ):
            self.advance()  # (
            name = self.advance().text
            self.advance()  # :
            dom = self.parse_expr()
            self.expect("RPAREN", "')' after the domain of '%s'" % name)
            self.expect("ARROW", "'->' after '(%s : ...)'" % name)
            cod = self.parse_expr()
            return SPi(name, dom, cod)
        left = self.parse_app()
        if self.at("ARROW"):
            arrow = self.advance()
            if self.peek().kind in ("RPAREN", "PIPE", "EOF", "COLON", "ASSIGN", "DARROW"):
                self.error("expected a type after '->', but found %s" % _describe(self.peek()))
            cod = self.parse_expr()
            return SPi("_", left, cod)
        return left

    def _starts_atom(self, token):
        return token.kind in ("IDENT", "LPAREN", "Type", "Eq", "refl", "J")

    def parse_app(self) -> Surface:
        first = self._parse_atom()
        result = first
        while self._starts_atom(self.peek()):
            result = SApp(result, self._parse_atom())
        return result

    def _parse_atom(self) -> Surface:
        token = self.peek()
        if token.kind == "IDENT":
            self.advance()
            return SName(token.text, token.line, token.column)
        if token.kind == "LPAREN":
            self.advance()
            inner = self.parse_expr()
            self.expect("RPAREN", "')' to close the parenthesised expression")
            return inner
        if token.kind == "Type":
            self.advance()
            level = 0
            if self.at("NUMBER"):
                level = int(self.advance().text)
            return SType(level, token.line, token.column)
        if token.kind == "Eq":
            self.advance()
            ty = self._parse_atom()
            lhs = self._parse_atom()
            rhs = self._parse_atom()
            return SEq(ty, lhs, rhs)
        if token.kind == "refl":
            self.advance()
            ty = self._parse_atom()
            term = self._parse_atom()
            return SRefl(ty, term)
        if token.kind == "J":
            self.advance()
            ty = self._parse_atom()
            motive = self._parse_atom()
            base = self._parse_atom()
            lhs = self._parse_atom()
            rhs = self._parse_atom()
            proof = self._parse_atom()
            return SJ(ty, motive, base, lhs, rhs, proof)
        self.error("expected an expression, but found %s" % _describe(token), token)


def parse_program(text, source="<text>") -> Program:
    """Parse a whole program; raises :class:`ParseError` on bad input."""
    return Parser(text, source).parse_program()


def parse_expression(text, source="<term>") -> Surface:
    """Parse a single surface expression and reject trailing tokens."""
    parser = Parser(text, source)
    expression = parser.parse_expr()
    if not parser.at("EOF"):
        token = parser.peek()
        parser.error("unexpected %s after the expression" % _describe(token), token)
    return expression
