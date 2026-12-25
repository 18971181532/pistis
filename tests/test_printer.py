"""Tests for printing core terms and surface expressions as parseable text."""

import unittest

from pistis.parser import parse_expression
from pistis.printer import format_surface, format_term
from pistis.syntax import (
    SApp,
    SEq,
    SJ,
    SLam,
    SName,
    SPi,
    SRefl,
    SType,
    TApp,
    TConst,
    TEq,
    TJ,
    TLam,
    TPi,
    TRefl,
    TType,
    TVar,
)

NAT = TConst("Nat")
ZERO = TConst("zero")


class AtomTests(unittest.TestCase):
    def test_constants(self):
        self.assertEqual(format_term(TConst("plus_comm")), "plus_comm")

    def test_types(self):
        self.assertEqual(format_term(TType(0)), "Type 0")
        self.assertEqual(format_term(TType(7)), "Type 7")

    def test_variables_use_the_context(self):
        self.assertEqual(format_term(TVar(0), ("x",)), "x")
        self.assertEqual(format_term(TVar(1), ("x", "Nat")), "Nat")

    def test_unbound_variable_is_an_error(self):
        with self.assertRaises(ValueError) as caught:
            format_term(TVar(0))
        self.assertEqual(str(caught.exception), "variable 0 is not bound by the printed term")

    def test_unbound_inner_variable_names_the_index(self):
        with self.assertRaises(ValueError) as caught:
            format_term(TVar(3), ("a",))
        self.assertIn("variable 3", str(caught.exception))

    def test_non_term_is_a_type_error(self):
        with self.assertRaises(TypeError):
            format_term("Nat")

    def test_surface_non_expression_is_a_type_error(self):
        with self.assertRaises(TypeError):
            format_surface(TConst("Nat"))


class ApplicationTests(unittest.TestCase):
    def test_application_is_juxtaposition(self):
        self.assertEqual(format_term(TApp(TConst("suc"), ZERO)), "suc zero")

    def test_application_is_left_associative_without_parentheses(self):
        term = TApp(TApp(TConst("plus"), ZERO), TApp(TConst("suc"), ZERO))
        self.assertEqual(format_term(term), "plus zero (suc zero)")

    def test_arrow_argument_is_parenthesised(self):
        arrow = TPi("x", NAT, NAT)
        self.assertEqual(format_term(TApp(TConst("f"), arrow)), "f (Nat -> Nat)")

    def test_lambda_argument_is_parenthesised(self):
        lam = TLam("x", TVar(0))
        self.assertEqual(format_term(TApp(TConst("f"), lam)), "f (fun x => x)")

    def test_lambda_function_is_parenthesised(self):
        term = TApp(TLam("x", TVar(0)), TConst("a"))
        self.assertEqual(format_term(term), "(fun x => x) a")

    def test_eq_argument_is_parenthesised(self):
        eq = TEq(NAT, ZERO, ZERO)
        self.assertEqual(format_term(TApp(TConst("f"), eq)), "f (Eq Nat zero zero)")

    def test_arrow_function_is_parenthesised(self):
        arrow = TPi("x", NAT, NAT)
        term = TApp(arrow, ZERO)
        self.assertEqual(format_term(term), "(Nat -> Nat) zero")


class LambdaTests(unittest.TestCase):
    def test_single_binder(self):
        self.assertEqual(format_term(TLam("x", TVar(0))), "fun x => x")

    def test_binders_are_folded(self):
        term = TLam("x", TLam("y", TApp(TVar(1), TVar(0))))
        self.assertEqual(format_term(term), "fun x y => x y")

    def test_unused_underscore_stays_underscore(self):
        term = TLam("_", TConst("true"))
        self.assertEqual(format_term(term), "fun _ => true")

    def test_used_underscore_gets_a_real_name(self):
        term = TLam("_", TVar(0))
        self.assertEqual(format_term(term), "fun x => x")

    def test_used_underscore_avoids_taken_names(self):
        term = TLam("_", TApp(TVar(1), TVar(0)))
        outer = TLam("x", term)
        self.assertEqual(format_term(outer), "fun x x1 => x x1")

    def test_shadowed_binder_is_renamed(self):
        term = TLam("x", TLam("x", TVar(0)))
        self.assertEqual(format_term(term), "fun x x1 => x1")

    def test_inner_binder_avoids_outer_scope_names(self):
        term = TLam("x", TVar(0))
        self.assertEqual(format_term(term, ("x",)), "fun x1 => x1")

    def test_lambda_body_can_be_an_arrow(self):
        body = TPi("y", NAT, NAT)
        self.assertEqual(format_term(TLam("x", body)), "fun x => Nat -> Nat")

    def test_lambda_inside_arrow_codomain_needs_no_parentheses(self):
        term = TPi("_", NAT, TLam("x", TVar(0)))
        self.assertEqual(format_term(term), "Nat -> fun x => x")

    def test_lambda_as_arrow_domain_is_parenthesised(self):
        term = TPi("_", TLam("x", TVar(0)), NAT)
        self.assertEqual(format_term(term), "(fun x => x) -> Nat")


class PiTests(unittest.TestCase):
    def test_non_dependent_arrow(self):
        term = TPi("_", NAT, TConst("Bool"))
        self.assertEqual(format_term(term), "Nat -> Bool")

    def test_binder_not_used_in_codomain_is_printed_as_an_arrow(self):
        term = TPi("x", NAT, TConst("Bool"))
        self.assertEqual(format_term(term), "Nat -> Bool")

    def test_dependent_arrow(self):
        term = TPi("x", NAT, TVar(0))
        self.assertEqual(format_term(term), "(x : Nat) -> x")

    def test_dependent_arrow_with_type_domain(self):
        term = TPi("A", TType(0), TPi("_", TVar(0), TVar(1)))
        self.assertEqual(format_term(term), "(A : Type 0) -> A -> A")

    def test_arrows_are_right_associative(self):
        term = TPi("_", NAT, TPi("_", NAT, NAT))
        self.assertEqual(format_term(term), "Nat -> Nat -> Nat")

    def test_arrow_as_codomain_needs_no_parentheses(self):
        term = TPi("x", NAT, TPi("y", TVar(0), TVar(0)))
        self.assertEqual(format_term(term), "(x : Nat) -> (y : x) -> y")

    def test_arrow_domain_is_parenthesised(self):
        inner = TPi("_", NAT, NAT)
        term = TPi("_", inner, NAT)
        self.assertEqual(format_term(term), "(Nat -> Nat) -> Nat")

    def test_dependent_domain_is_parenthesised(self):
        inner = TPi("x", NAT, TVar(0))
        term = TPi("_", inner, NAT)
        self.assertEqual(format_term(term), "((x : Nat) -> x) -> Nat")

    def test_underscore_dependent_binder_is_renamed(self):
        term = TPi("_", NAT, TVar(0))
        self.assertEqual(format_term(term), "(x : Nat) -> x")

    def test_binder_avoids_capture_of_the_context(self):
        term = TPi("x", NAT, TVar(0))
        self.assertEqual(format_term(term, ("x",)), "(x1 : Nat) -> x1")

    def test_nondependent_codomain_sees_outer_variables(self):
        # The codomain lives under the binder even though it is not printed.
        term = TPi("x", NAT, TVar(1))
        self.assertEqual(format_term(term, ("A",)), "Nat -> A")

    def test_pi_in_application_argument(self):
        arrow = TPi("x", NAT, TVar(0))
        self.assertEqual(format_term(TApp(TConst("f"), arrow)), "f ((x : Nat) -> x)")


class EqReflJTests(unittest.TestCase):
    def test_eq_of_atoms(self):
        self.assertEqual(format_term(TEq(NAT, ZERO, ZERO)), "Eq Nat zero zero")

    def test_eq_arguments_are_parenthesised_when_compound(self):
        term = TEq(NAT, TApp(TConst("suc"), ZERO), ZERO)
        self.assertEqual(format_term(term), "Eq Nat (suc zero) zero")

    def test_eq_type_argument_is_an_atom(self):
        term = TEq(TApp(TConst("List"), NAT), ZERO, ZERO)
        self.assertEqual(format_term(term), "Eq (List Nat) zero zero")

    def test_refl_of_atoms(self):
        self.assertEqual(format_term(TRefl(NAT, ZERO)), "refl Nat zero")

    def test_refl_argument_is_parenthesised(self):
        term = TRefl(NAT, TApp(TConst("suc"), ZERO))
        self.assertEqual(format_term(term), "refl Nat (suc zero)")

    def test_j_of_atoms(self):
        term = TJ(NAT, TConst("m"), TConst("b"), ZERO, ZERO, TConst("p"))
        self.assertEqual(format_term(term), "J Nat m b zero zero p")

    def test_j_parenthesises_compound_arguments(self):
        motive = TLam("a", TLam("b", TConst("P")))
        base = TLam("a", TRefl(NAT, TVar(0)))
        proof = TApp(TConst("f"), TConst("p"))
        term = TJ(NAT, motive, base, ZERO, ZERO, proof)
        self.assertEqual(
            format_term(term),
            "J Nat (fun a b => P) (fun a => refl Nat a) zero zero (f p)",
        )

    def test_eq_inside_eq_is_parenthesised(self):
        inner = TEq(NAT, ZERO, ZERO)
        self.assertEqual(format_term(TEq(TConst("Prop"), inner, inner)), "Eq Prop (Eq Nat zero zero) (Eq Nat zero zero)")


class TermRoundTripTests(unittest.TestCase):
    """format_term output must parse back to the same surface structure."""

    CASES = [
        TConst("Nat"),
        TType(0),
        TApp(TApp(TConst("plus"), TConst("one")), TConst("two")),
        TLam("x", TVar(0)),
        TLam("x", TLam("y", TApp(TVar(1), TVar(0)))),
        TPi("_", NAT, NAT),
        TPi("x", NAT, TVar(0)),
        TPi("A", TType(0), TPi("_", TApp(TConst("List"), TVar(0)), TApp(TConst("List"), TVar(1)))),
        TEq(NAT, TApp(TConst("suc"), ZERO), ZERO),
        TRefl(NAT, ZERO),
        TJ(NAT, TConst("m"), TConst("b"), ZERO, ZERO, TConst("p")),
        TApp(TConst("f"), TLam("x", TVar(0))),
        TApp(TLam("x", TVar(0)), ZERO),
    ]

    def test_printed_terms_parse(self):
        for term in self.CASES:
            with self.subTest(term=term):
                text = format_term(term)
                surface = parse_expression(text, "<roundtrip>")
                self.assertIsNotNone(surface)

    def test_printed_terms_parse_to_raw_syntax(self):
        # format_term never invents free names, so parsing the text does not
        # need an environment to resolve it.
        self.assertEqual(parse_expression(format_term(TLam("x", TVar(0)))), SLam("x", SName("x")))
        self.assertEqual(
            parse_expression(format_term(TPi("x", NAT, TVar(0)))),
            SPi("x", SName("Nat"), SName("x")),
        )
        self.assertEqual(
            parse_expression(format_term(TPi("_", NAT, NAT))),
            SPi("_", SName("Nat"), SName("Nat")),
        )
        self.assertEqual(parse_expression(format_term(TType(0))), SType(0))

    def test_printing_is_idempotent_textually(self):
        for term in self.CASES:
            with self.subTest(term=term):
                text = format_term(term)
                surface = parse_expression(text, "<roundtrip>")
                self.assertEqual(format_surface(surface), text)


class SurfacePrintingTests(unittest.TestCase):
    def test_names_and_types(self):
        self.assertEqual(format_surface(SName("Nat")), "Nat")
        self.assertEqual(format_surface(SType(0)), "Type 0")
        self.assertEqual(format_surface(SType(3)), "Type 3")

    def test_application(self):
        app = SApp(SApp(SName("plus"), SName("one")), SName("two"))
        self.assertEqual(format_surface(app), "plus one two")

    def test_parenthesises_compound_arguments(self):
        app = SApp(SName("f"), SApp(SName("g"), SName("x")))
        self.assertEqual(format_surface(app), "f (g x)")

    def test_lambda_folding(self):
        term = SLam("x", SLam("y", SApp(SName("x"), SName("y"))))
        self.assertEqual(format_surface(term), "fun x y => x y")

    def test_arrow_forms(self):
        self.assertEqual(format_surface(SPi("_", SName("Nat"), SName("Nat"))), "Nat -> Nat")
        self.assertEqual(format_surface(SPi("x", SName("Nat"), SName("x"))), "(x : Nat) -> x")

    def test_arrow_domain_is_parenthesised(self):
        term = SPi("_", SPi("_", SName("A"), SName("B")), SName("C"))
        self.assertEqual(format_surface(term), "(A -> B) -> C")

    def test_lambda_as_argument_is_parenthesised(self):
        term = SApp(SName("f"), SLam("x", SName("x")))
        self.assertEqual(format_surface(term), "f (fun x => x)")

    def test_lambda_as_arrow_domain_is_parenthesised(self):
        term = SPi("_", SLam("x", SName("x")), SName("Nat"))
        self.assertEqual(format_surface(term), "(fun x => x) -> Nat")

    def test_eq_refl_j(self):
        eq = SEq(SName("Nat"), SApp(SName("suc"), SName("zero")), SName("zero"))
        self.assertEqual(format_surface(eq), "Eq Nat (suc zero) zero")
        refl = SRefl(SName("Nat"), SName("zero"))
        self.assertEqual(format_surface(refl), "refl Nat zero")
        j = SJ(
            SName("Nat"),
            SLam("a", SLam("b", SName("P"))),
            SName("b"),
            SName("zero"),
            SName("zero"),
            SName("p"),
        )
        self.assertEqual(format_surface(j), "J Nat (fun a b => P) b zero zero p")

    def test_round_trip_of_representative_surfaces(self):
        texts = [
            "Nat",
            "Type 0",
            "fun x => x",
            "fun x y => plus x y",
            "Nat -> Nat",
            "(x : Nat) -> Eq Nat x x",
            "(A : Type 0) -> A -> A",
            "plus (suc zero) zero",
            "Eq Nat (suc zero) zero",
            "refl Nat zero",
            "J Nat (fun a b _ => Eq Nat a b) (fun a => refl Nat a) zero zero p",
            "(fun x => x) zero",
            "f (fun x => x)",
        ]
        for text in texts:
            with self.subTest(text=text):
                surface = parse_expression(text, "<test>")
                printed = format_surface(surface)
                self.assertEqual(parse_expression(printed, "<test>"), surface)


if __name__ == "__main__":
    unittest.main()
