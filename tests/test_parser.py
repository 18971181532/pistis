"""Tests for the lexer and the recursive-descent parser."""

import unittest

from pistis.errors import ParseError
from pistis.parser import Parser, parse_expression, parse_program, tokenize
from pistis.printer import format_surface
from pistis.syntax import (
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
)

from tests.support import expect_parse_error


class TokenTests(unittest.TestCase):
    def kinds(self, text):
        return [(token.kind, token.text) for token in tokenize(text)[:-1]]

    def test_empty_input_has_only_eof(self):
        tokens = tokenize("")
        self.assertEqual(len(tokens), 1)
        self.assertEqual(tokens[0].kind, "EOF")
        self.assertEqual((tokens[0].line, tokens[0].column), (1, 1))

    def test_keywords_are_their_own_kinds(self):
        self.assertEqual(
            self.kinds("data where def fun Type Eq refl J"),
            [
                ("data", "data"),
                ("where", "where"),
                ("def", "def"),
                ("fun", "fun"),
                ("Type", "Type"),
                ("Eq", "Eq"),
                ("refl", "refl"),
                ("J", "J"),
            ],
        )

    def test_identifiers_and_numbers(self):
        self.assertEqual(
            self.kinds("Nat x' _x0 plus_2 0 42"),
            [
                ("IDENT", "Nat"),
                ("IDENT", "x'"),
                ("IDENT", "_x0"),
                ("IDENT", "plus_2"),
                ("NUMBER", "0"),
                ("NUMBER", "42"),
            ],
        )

    def test_symbols(self):
        self.assertEqual(
            self.kinds("( ) : := -> => |"),
            [
                ("LPAREN", "("),
                ("RPAREN", ")"),
                ("COLON", ":"),
                ("ASSIGN", ":="),
                ("ARROW", "->"),
                ("DARROW", "=>"),
                ("PIPE", "|"),
            ],
        )

    def test_comments_run_to_end_of_line(self):
        tokens = tokenize("Nat -- this is ignored ( ) :\nBool")
        self.assertEqual([(t.kind, t.text) for t in tokens[:-1]], [("IDENT", "Nat"), ("IDENT", "Bool")])

    def test_comment_at_end_of_file(self):
        self.assertEqual([(t.kind, t.text) for t in tokenize("Nat -- trailing")[:-1]], [("IDENT", "Nat")])

    def test_positions(self):
        tokens = tokenize("data Nat :\n  Type 0")
        positions = [(t.text, t.line, t.column) for t in tokens[:-1]]
        self.assertEqual(
            positions,
            [
                ("data", 1, 1),
                ("Nat", 1, 6),
                (":", 1, 10),
                ("Type", 2, 3),
                ("0", 2, 8),
            ],
        )

    def test_comment_keeps_line_count(self):
        tokens = tokenize("-- first\n\nNat")
        nat = tokens[0]
        self.assertEqual((nat.text, nat.line, nat.column), ("Nat", 3, 1))

    def test_unicode_letters_are_identifiers(self):
        self.assertEqual(self.kinds("α β'"), [("IDENT", "α"), ("IDENT", "β'")])

    def test_lone_minus_is_rejected(self):
        with self.assertRaises(ParseError) as caught:
            tokenize("a - b")
        self.assertEqual(caught.exception.message, "unexpected character '-'")
        self.assertEqual((caught.exception.line, caught.exception.column), (1, 3))

    def test_equals_alone_is_rejected(self):
        with self.assertRaises(ParseError) as caught:
            tokenize("a = b")
        self.assertEqual(caught.exception.message, "unexpected character '='")
        self.assertEqual(caught.exception.column, 3)

    def test_latin_one_space_does_not_add_space_character(self):
        with self.assertRaises(ParseError) as caught:
            tokenize("a\u00a0b")
        self.assertIn("unexpected character", caught.exception.message)


class ExpressionTests(unittest.TestCase):
    def parse(self, text):
        return parse_expression(text)

    def test_variable(self):
        self.assertEqual(self.parse("zero"), SName("zero"))

    def test_parentheses_are_transparent(self):
        self.assertEqual(self.parse("((zero))"), SName("zero"))

    def test_application_is_left_associative(self):
        self.assertEqual(
            self.parse("f a b c"),
            SApp(SApp(SApp(SName("f"), SName("a")), SName("b")), SName("c")),
        )

    def test_lambda_multiple_binders_nest(self):
        self.assertEqual(
            self.parse("fun x y z => x"),
            SLam("x", SLam("y", SLam("z", SName("x")))),
        )

    def test_lambda_body_extends_to_the_right(self):
        self.assertEqual(
            self.parse("fun x => f x"),
            SLam("x", SApp(SName("f"), SName("x"))),
        )

    def test_lambda_as_argument_needs_parentheses(self):
        self.assertEqual(
            self.parse("f (fun x => x) y"),
            SApp(SApp(SName("f"), SLam("x", SName("x"))), SName("y")),
        )

    def test_arrow_is_right_associative_and_non_dependent(self):
        self.assertEqual(
            self.parse("A -> B -> C"),
            SPi("_", SName("A"), SPi("_", SName("B"), SName("C"))),
        )

    def test_dependent_arrow(self):
        self.assertEqual(
            self.parse("(x : A) -> B"),
            SPi("x", SName("A"), SName("B")),
        )

    def test_dependent_arrow_nests_in_codomain(self):
        self.assertEqual(
            self.parse("(A : Type 0) -> (x : A) -> A"),
            SPi("A", SType(0), SPi("x", SName("A"), SName("A"))),
        )

    def test_arrow_chain_with_lambda_codomain(self):
        parsed = self.parse("Nat -> fun x => x")
        self.assertEqual(parsed, SPi("_", SName("Nat"), SLam("x", SName("x"))))

    def test_type_with_and_without_level(self):
        self.assertEqual(self.parse("Type"), SType(0))
        self.assertEqual(self.parse("Type 0"), SType(0))
        self.assertEqual(self.parse("Type 7"), SType(7))

    def test_type_takes_identifier_argument_as_application(self):
        self.assertEqual(self.parse("Type x"), SApp(SType(0), SName("x")))

    def test_eq_takes_three_atoms(self):
        self.assertEqual(
            self.parse("Eq Nat (suc x) zero"),
            SEq(SName("Nat"), SApp(SName("suc"), SName("x")), SName("zero")),
        )

    def test_eq_type_argument_is_one_atom(self):
        self.assertEqual(
            self.parse("Eq (List A) xs ys"),
            SEq(SApp(SName("List"), SName("A")), SName("xs"), SName("ys")),
        )

    def test_refl_takes_two_atoms(self):
        self.assertEqual(self.parse("refl Nat x"), SRefl(SName("Nat"), SName("x")))

    def test_j_takes_six_atoms(self):
        parsed = self.parse("J A (fun a b _ => Eq A a b) (fun a => refl A a) x y p")
        self.assertIsInstance(parsed, SJ)
        self.assertEqual(parsed.ty, SName("A"))
        self.assertEqual(parsed.lhs, SName("x"))
        self.assertEqual(parsed.rhs, SName("y"))
        self.assertEqual(parsed.proof, SName("p"))

    def test_eq_form_can_be_an_arrow_domain(self):
        self.assertEqual(
            self.parse("Eq Nat x y -> Eq Nat y x"),
            SPi("_", SEq(SName("Nat"), SName("x"), SName("y")), SEq(SName("Nat"), SName("y"), SName("x"))),
        )

    def test_application_of_a_parenthesised_lambda(self):
        self.assertEqual(
            self.parse("(fun x => x) a"),
            SApp(SLam("x", SName("x")), SName("a")),
        )

    def test_dependent_arrow_as_domain_needs_parentheses(self):
        parsed = self.parse("((x : A) -> B) -> C")
        self.assertEqual(
            parsed,
            SPi("_", SPi("x", SName("A"), SName("B")), SName("C")),
        )


class ProgramTests(unittest.TestCase):
    def test_empty_program(self):
        program = parse_program("")
        self.assertEqual(program.decls, ())

    def test_single_data_declaration_with_two_constructors(self):
        program = parse_program(
            "data Nat : Type 0 where\n  | zero : Nat\n  | suc : (n : Nat) -> Nat"
        )
        self.assertEqual(len(program.decls), 1)
        decl = program.decls[0]
        self.assertIsInstance(decl, DataDecl)
        self.assertEqual(decl.name, "Nat")
        self.assertEqual(decl.params, ())
        self.assertEqual(decl.sort_level, 0)
        self.assertEqual([name for name, _type in decl.ctors], ["zero", "suc"])
        self.assertEqual(decl.line, 1)

    def test_data_without_constructors(self):
        program = parse_program("data Void : Type 0 where")
        decl = program.decls[0]
        self.assertEqual(decl.ctors, ())

    def test_data_with_parameters(self):
        program = parse_program(
            "data List (A : Type 0) : Type 0 where\n"
            "  | nil : List A\n"
            "  | cons : (a : A) -> (xs : List A) -> List A\n"
        )
        decl = program.decls[0]
        self.assertEqual(decl.params, (("A", SType(0)),))
        self.assertEqual(len(decl.ctors), 2)

    def test_data_with_nonzero_sort_is_parsed_and_left_to_the_kernel(self):
        decl = parse_program("data T : Type 2 where").decls[0]
        self.assertEqual(decl.sort_level, 2)

    def test_data_without_where_is_a_parse_error(self):
        error = expect_parse_error("data Nat : Type 0", "expected 'where'", line=1)
        self.assertIn("data type 'Nat'", error.message)

    def test_data_without_colon(self):
        expect_parse_error("data Nat Type 0 where", "expected ':' after the header of data type 'Nat'")

    def test_data_sort_must_be_type(self):
        expect_parse_error(
            "data Nat : Set where",
            "the sort of data type 'Nat' must be written 'Type 0', but found 'Set'",
        )

    def test_data_name_underscore_is_rejected(self):
        expect_parse_error("data _ : Type 0 where", "'_' cannot be used as a data type name")

    def test_parameter_name_underscore_is_rejected(self):
        expect_parse_error(
            "data T (_ : Type 0) : Type 0 where",
            "'_' cannot be used as a parameter name",
        )

    def test_parameter_needs_colon(self):
        expect_parse_error(
            "data T (A Type 0) : Type 0 where",
            "expected ':' after the parameter name 'A'",
        )

    def test_parameter_needs_closing_paren(self):
        expect_parse_error(
            "data T (A : Type 0 : Type 0 where",
            "expected ')' after the type of parameter 'A'",
        )

    def test_constructor_needs_colon(self):
        expect_parse_error(
            "data T : Type 0 where | c T",
            "expected ':' after the constructor name 'c'",
        )

    def test_constructor_needs_a_name(self):
        expect_parse_error(
            "data T : Type 0 where | : T",
            "expected a constructor name, but found ':'",
        )

    def test_constructor_name_underscore_is_rejected(self):
        expect_parse_error("data T : Type 0 where | _ : T", "'_' cannot be used as a constructor name")

    def test_trailing_pipe_is_an_error(self):
        expect_parse_error(
            "data T : Type 0 where | c : T |",
            "expected a constructor name, but found end of input",
        )

    def test_data_needs_a_name(self):
        expect_parse_error("data : Type 0 where", "expected a data type name, but found ':'")

    def test_def_requires_a_type_and_body(self):
        program = parse_program("def one : Nat := suc zero")
        decl = program.decls[0]
        self.assertIsInstance(decl, DefDecl)
        self.assertEqual(decl.name, "one")
        self.assertEqual(decl.type, SName("Nat"))
        self.assertEqual(decl.body, SApp(SName("suc"), SName("zero")))
        self.assertEqual(decl.line, 1)

    def test_def_binders_become_pi_and_lambda(self):
        program = parse_program("def id (A : Type 0) (x : A) : A := x")
        decl = program.decls[0]
        self.assertEqual(
            decl.type,
            SPi("A", SType(0), SPi("x", SName("A"), SName("A"))),
        )
        self.assertEqual(decl.body, SLam("A", SLam("x", SName("x"))))

    def test_def_binder_without_type_is_an_error(self):
        expect_parse_error("def id (x) : Nat := x", "expected ':' after the binder name 'x'")

    def test_def_needs_name(self):
        expect_parse_error("def : Nat := zero", "expected a definition name, but found ':'")

    def test_def_name_cannot_be_reserved(self):
        expect_parse_error("def fun : Nat := zero", "expected a definition name, but found 'fun'")

    def test_def_needs_colon(self):
        expect_parse_error("def x Nat := zero", "expected ':' before the type of definition 'x'")

    def test_def_needs_assign(self):
        expect_parse_error("def x : Nat\ndef y : Nat := zero", "expected ':=' after the type of definition 'x', but found 'def'")

    def test_def_needs_a_body(self):
        expect_parse_error("def x : Nat :=", "expected an expression, but found end of input")

    def test_missing_close_paren_in_def(self):
        expect_parse_error(
            "def f (x : Nat : Nat := x",
            "expected ')' after the type of binder 'x'",
        )

    def test_declaration_must_start_with_data_or_def(self):
        expect_parse_error("Nat : Type 0", "expected 'data' or 'def' at the start of a declaration, but found 'Nat'")

    def test_trailing_token_after_definition(self):
        expect_parse_error(
            "def x : Nat := zero\n)",
            "expected 'data' or 'def' at the start of a declaration, but found ')'",
        )

    def test_multiple_declarations_keep_order(self):
        program = parse_program(
            "data A : Type 0 where\ndef a : A -> A := fun x => x\ndata B : Type 0 where\n"
        )
        self.assertEqual([decl.name for decl in program.decls], ["A", "a", "B"])
        self.assertEqual([decl.line for decl in program.decls], [1, 2, 3])


class ExpressionErrorTests(unittest.TestCase):
    def test_empty_expression(self):
        error = expect_parse_error("data T : Type 0 where | c :", "expected an expression", line=1)
        self.assertIn("end of input", error.message)

    def test_lambda_needs_binder(self):
        expect_parse_error(
            "def f : Nat := fun => zero",
            "expected at least one binder name after 'fun', but found '=>'",
        )

    def test_lambda_needs_darrow(self):
        expect_parse_error(
            "def f : Nat := fun x zero",
            "expected '=>' after the binders of a function, but found end of input",
        )

    def test_arrow_needs_codomain(self):
        expect_parse_error(
            "def f : Nat -> := zero",
            "expected a type after '->', but found ':='",
        )

    def test_dependent_arrow_needs_arrow(self):
        expect_parse_error(
            "def f : (x : Nat) := x",
            "expected '->' after '(x : ...)', but found ':='",
        )

    def test_dependent_arrow_needs_close_paren(self):
        expect_parse_error(
            "def f : (x : Nat -> Nat := x",
            "expected ')' after the domain of 'x', but found ':='",
        )

    def test_unclosed_parenthesis(self):
        expect_parse_error(
            "def f : Nat := (zero",
            "expected ')' to close the parenthesised expression, but found end of input",
        )

    def test_eq_needs_three_atoms(self):
        expect_parse_error(
            "def f : Nat := Eq Nat zero",
            "expected an expression, but found end of input",
        )

    def test_j_needs_six_atoms(self):
        expect_parse_error(
            "def f : Nat := J Nat (fun a b _ => Eq Nat a b)",
            "expected an expression, but found end of input",
        )

    def test_parse_expression_rejects_trailing_tokens(self):
        with self.assertRaises(ParseError) as caught:
            parse_expression("zero )")
        self.assertEqual(caught.exception.message, "unexpected ')' after the expression")

    def test_parse_expression_empty(self):
        with self.assertRaises(ParseError) as caught:
            parse_expression("")
        self.assertEqual(caught.exception.message, "expected an expression, but found end of input")

    def test_error_positions_are_one_based(self):
        error = expect_parse_error(
            "data Nat : Type 0 where\n  | zero Nat\n",
            "expected ':' after the constructor name 'zero'",
        )
        self.assertEqual((error.line, error.column), (2, 10))

    def test_source_is_carried_on_errors(self):
        try:
            parse_program("data", "demo.pst")
        except ParseError as error:
            self.assertEqual(error.source, "demo.pst")
            self.assertTrue(str(error).startswith("demo.pst:1:5: "))
            self.assertEqual(error.location(), "demo.pst:1:5")
        else:
            self.fail("expected ParseError")

    def test_unexpected_character_position(self):
        error = expect_parse_error("def x : Nat := zero ?", "unexpected character '?'")
        self.assertEqual((error.line, error.column), (1, 21))


class ParserObjectTests(unittest.TestCase):
    def test_parser_exposes_position(self):
        parser = Parser("Nat Bool")
        self.assertEqual(parser.peek().text, "Nat")
        self.assertEqual(parser.advance().text, "Nat")
        self.assertEqual(parser.peek().text, "Bool")

    def test_advance_at_eof_stays(self):
        parser = Parser("")
        first = parser.advance()
        second = parser.advance()
        self.assertEqual(first.kind, "EOF")
        self.assertEqual(second.kind, "EOF")


class SurfacePrintingTests(unittest.TestCase):
    def test_roundtrip_of_every_expression_form(self):
        samples = [
            "zero",
            "f a b",
            "fun x y => x y",
            "(x : A) -> B",
            "A -> B -> C",
            "Eq (List A) (cons A a xs) (nil A)",
            "refl Nat zero",
            "J A (fun a b _ => Eq A b a) (fun a => refl A a) x y p",
            "((x : A) -> B) -> C",
            "Type 2",
        ]
        for text in samples:
            parsed = parse_expression(text)
            printed = format_surface(parsed)
            self.assertEqual(parse_expression(printed), parsed, text)

    def test_parentheses_are_added_where_needed(self):
        self.assertEqual(
            format_surface(parse_expression("f (fun x => x) (g a)")),
            "f (fun x => x) (g a)",
        )
        self.assertEqual(
            format_surface(parse_expression("Eq (List A) (cons A a xs) (nil A)")),
            "Eq (List A) (cons A a xs) (nil A)",
        )
        self.assertEqual(
            format_surface(parse_expression("((x : A) -> B) -> C")),
            "((x : A) -> B) -> C",
        )

    def test_lambdas_collapse_in_printed_form(self):
        self.assertEqual(format_surface(parse_expression("fun x => fun y => x")), "fun x y => x")


if __name__ == "__main__":
    unittest.main()
