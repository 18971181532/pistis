"""Tests for the text reports in pistis.report."""

import unittest

from pistis.kernel import check_source
from pistis.report import check_summary, data_header, def_header, eval_lines, plural, show_lines
from pistis.syntax import TType
from tests.support import LIST, NAT, NAT_PLUS, env_of


class PluralTests(unittest.TestCase):
    def test_singular(self):
        self.assertEqual(plural(1, "declaration"), "declaration")
        self.assertEqual(plural(1, "symbol"), "symbol")

    def test_zero_uses_the_plural(self):
        self.assertEqual(plural(0, "declaration"), "declarations")

    def test_several(self):
        self.assertEqual(plural(2, "symbol"), "symbols")
        self.assertEqual(plural(17, "symbol"), "symbols")

    def test_irregular_plural(self):
        self.assertEqual(plural(1, "index", "indices"), "index")
        self.assertEqual(plural(2, "index", "indices"), "indices")
        self.assertEqual(plural(0, "index", "indices"), "indices")


class HeaderTests(unittest.TestCase):
    def test_data_header_without_parameters(self):
        env = env_of(NAT)
        self.assertEqual(data_header(env, env.entries["Nat"]), "data Nat : Type 0")

    def test_data_header_with_parameters(self):
        env = env_of(LIST)
        self.assertEqual(data_header(env, env.entries["List"]), "data List (A : Type 0) : Type 0")

    def test_data_header_with_dependent_parameters(self):
        env = env_of(
            NAT
            + "data Some (F : Nat -> Type 0) : Type 0 where\n"
            "  | pack : (n : Nat) -> F n -> Some F\n"
        )
        self.assertEqual(
            data_header(env, env.entries["Some"]),
            "data Some (F : Nat -> Type 0) : Type 0",
        )

    def test_data_header_two_parameters(self):
        env = env_of(
            "data Prod (A : Type 0) (B : Type 0) : Type 0 where\n"
            "  | pair : (a : A) -> (b : B) -> Prod A B\n"
        )
        self.assertEqual(
            data_header(env, env.entries["Prod"]),
            "data Prod (A : Type 0) (B : Type 0) : Type 0",
        )

    def test_def_header(self):
        env = env_of(NAT, "def one : Nat := suc zero")
        self.assertEqual(def_header(env, env.entries["one"]), "def one : Nat")
        env = env_of(NAT_PLUS)
        self.assertEqual(
            def_header(env, env.entries["plus"]),
            "def plus : Nat -> Nat -> Nat",
        )

    def test_def_header_for_polymorphic_definition(self):
        env = env_of(NAT, "def id (A : Type 0) (x : A) : A := x")
        self.assertEqual(def_header(env, env.entries["id"]), "def id : (A : Type 0) -> A -> A")


class ShowLinesTests(unittest.TestCase):
    def test_nat(self):
        env = env_of(NAT)
        self.assertEqual(
            show_lines(env),
            [
                "data Nat : Type 0",
                "  zero : Nat",
                "  suc : Nat -> Nat",
                "  nat_elim : (P : Nat -> Type 0) -> P zero -> "
                "((n : Nat) -> P n -> P (suc n)) -> (target : Nat) -> P target",
            ],
        )

    def test_void(self):
        env = env_of("data Void : Type 0 where")
        self.assertEqual(
            show_lines(env),
            [
                "data Void : Type 0",
                "  void_elim : (P : Void -> Type 0) -> (target : Void) -> P target",
            ],
        )

    def test_list(self):
        env = env_of(LIST)
        self.assertEqual(
            show_lines(env),
            [
                "data List (A : Type 0) : Type 0",
                "  nil : (A : Type 0) -> List A",
                "  cons : (A : Type 0) -> A -> List A -> List A",
                "  list_elim : (A : Type 0) -> (P : List A -> Type 0) -> P (nil A) -> "
                "((a : A) -> (xs : List A) -> P xs -> P (cons A a xs)) -> "
                "(target : List A) -> P target",
            ],
        )

    def test_declarations_appear_in_source_order(self):
        env = env_of(NAT, "def one : Nat := suc zero", "def two : Nat := suc one")
        self.assertEqual(
            show_lines(env)[-2:],
            ["def one : Nat", "def two : Nat"],
        )

    def test_data_then_definition_order(self):
        env = env_of("data Unit : Type 0 where | unit : Unit", NAT)
        lines = show_lines(env)
        self.assertEqual(lines[0], "data Unit : Type 0")
        self.assertIn("  unit : Unit", lines)
        self.assertIn("data Nat : Type 0", lines)
        unit_elim = [i for i, line in enumerate(lines) if "unit_elim :" in line][0]
        self.assertLess(unit_elim, lines.index("data Nat : Type 0"))

    def test_empty_environment_has_no_lines(self):
        self.assertEqual(show_lines(check_source("", "<test>")), [])

    def test_returns_a_fresh_list(self):
        env = env_of(NAT)
        first = show_lines(env)
        second = show_lines(env)
        self.assertIsNot(first, second)
        self.assertEqual(first, second)


class SummaryTests(unittest.TestCase):
    def test_empty_program(self):
        env = check_source("", "empty.pst")
        self.assertEqual(
            check_summary(env, "empty.pst"),
            "empty.pst: 0 declarations checked (0 symbols)",
        )

    def test_single_data_declaration(self):
        env = check_source("data Unit : Type 0 where | unit : Unit", "unit.pst")
        self.assertEqual(
            check_summary(env, "unit.pst"),
            "unit.pst: 1 declaration checked (3 symbols)",
        )

    def test_single_definition(self):
        env = env_of("data Unit : Type 0 where | unit : Unit", "def x : Unit := unit")
        self.assertEqual(
            check_summary(env, "u.pst"),
            "u.pst: 2 declarations checked (4 symbols)",
        )

    def test_nat_example_summary(self):
        env = env_of(NAT, "def one : Nat := suc zero", "def two : Nat := suc one")
        self.assertEqual(
            check_summary(env, "examples/x.pst"),
            "examples/x.pst: 3 declarations checked (6 symbols)",
        )

    def test_symbols_count_generated_helpers(self):
        # List contributes List, nil, cons and list_elim = 4 symbols.
        env = env_of(LIST)
        self.assertEqual(
            check_summary(env, "<test>"),
            "<test>: 1 declaration checked (4 symbols)",
        )

    def test_symbol_count_equals_entries(self):
        env = env_of(NAT_PLUS)
        self.assertIn("(%d symbols)" % len(env.entries), check_summary(env, "x"))


class EvalLinesTests(unittest.TestCase):
    def test_format(self):
        self.assertEqual(
            eval_lines("plus", "Nat -> Nat -> Nat", "fun n m => n"),
            [
                "plus",
                "  type        Nat -> Nat -> Nat",
                "  normal form fun n m => n",
            ],
        )

    def test_indentation_is_stable(self):
        lines = eval_lines("t", "A", "B")
        self.assertEqual(lines[1][:14], "  type        ")
        self.assertEqual(lines[2][:14], "  normal form ")
        self.assertEqual(len(lines), 3)


if __name__ == "__main__":
    unittest.main()
