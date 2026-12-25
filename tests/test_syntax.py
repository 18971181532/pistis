"""Tests for core-term utilities and surface representations in pistis.syntax."""

import dataclasses
import unittest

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
    TApp,
    TConst,
    TEq,
    TJ,
    TLam,
    TPi,
    TRefl,
    TType,
    TVar,
    apply_many,
    shift,
    uses_var,
)


class ApplyManyTests(unittest.TestCase):
    def test_no_arguments_returns_the_term(self):
        term = TConst("x")
        self.assertEqual(apply_many(term, []), term)

    def test_single_argument(self):
        self.assertEqual(apply_many(TConst("f"), [TVar(0)]), TApp(TConst("f"), TVar(0)))

    def test_arguments_are_applied_left_to_right(self):
        result = apply_many(TConst("f"), [TVar(0), TVar(1)])
        self.assertEqual(result, TApp(TApp(TConst("f"), TVar(0)), TVar(1)))

    def test_accepts_any_iterable(self):
        result = apply_many(TConst("f"), (TVar(i) for i in (2, 3)))
        self.assertEqual(result, TApp(TApp(TConst("f"), TVar(2)), TVar(3)))


class ShiftTests(unittest.TestCase):
    def test_zero_amount_is_the_identity(self):
        term = TLam("x", TApp(TVar(0), TVar(5)))
        self.assertIs(shift(term, 0), term)

    def test_atoms(self):
        self.assertEqual(shift(TVar(0), 3), TVar(3))
        self.assertEqual(shift(TType(0), 3), TType(0))
        self.assertEqual(shift(TConst("Nat"), 3), TConst("Nat"))

    def test_cutoff_leaves_lower_variables_alone(self):
        self.assertEqual(shift(TVar(1), 2, cutoff=2), TVar(1))
        self.assertEqual(shift(TVar(2), 2, cutoff=2), TVar(4))
        self.assertEqual(shift(TVar(3), 2, cutoff=2), TVar(5))

    def test_application(self):
        term = TApp(TVar(0), TVar(1))
        self.assertEqual(shift(term, 1), TApp(TVar(1), TVar(2)))

    def test_lambda_shifts_the_body_one_deeper(self):
        term = TLam("x", TVar(0))
        self.assertEqual(shift(term, 2), TLam("x", TVar(0)))
        term = TLam("x", TVar(1))
        self.assertEqual(shift(term, 2), TLam("x", TVar(3)))

    def test_pi_shifts_domain_and_codomain_differently(self):
        term = TPi("x", TVar(0), TVar(0))
        self.assertEqual(shift(term, 1), TPi("x", TVar(1), TVar(0)))
        term = TPi("x", TConst("Nat"), TVar(1))
        self.assertEqual(shift(term, 1), TPi("x", TConst("Nat"), TVar(2)))

    def test_eq_and_refl(self):
        term = TEq(TVar(0), TVar(1), TVar(2))
        self.assertEqual(shift(term, 1), TEq(TVar(1), TVar(2), TVar(3)))
        term = TRefl(TVar(0), TVar(1))
        self.assertEqual(shift(term, 1), TRefl(TVar(1), TVar(2)))

    def test_j_shifts_every_field(self):
        term = TJ(TVar(0), TVar(1), TVar(2), TVar(3), TVar(4), TVar(5))
        self.assertEqual(
            shift(term, 1),
            TJ(TVar(1), TVar(2), TVar(3), TVar(4), TVar(5), TVar(6)),
        )

    def test_shifting_twice_matches_one_big_shift(self):
        term = TLam(
            "f",
            TApp(
                TVar(0),
                TPi("x", TVar(0), TEq(TVar(1), TVar(0), TVar(2))),
            ),
        )
        self.assertEqual(shift(shift(term, 2), 3), shift(term, 5))

    def test_negative_shift_moves_variables_down(self):
        self.assertEqual(shift(TVar(3), -1), TVar(2))

    def test_rejects_non_terms(self):
        with self.assertRaises(TypeError):
            shift("Nat", 1)


class UsesVarTests(unittest.TestCase):
    def test_atoms(self):
        self.assertTrue(uses_var(TVar(0), 0))
        self.assertFalse(uses_var(TVar(0), 1))
        self.assertFalse(uses_var(TType(0), 0))
        self.assertFalse(uses_var(TConst("Nat"), 0))

    def test_application(self):
        self.assertTrue(uses_var(TApp(TConst("f"), TVar(2)), 2))
        self.assertTrue(uses_var(TApp(TVar(2), TConst("f")), 2))
        self.assertFalse(uses_var(TApp(TConst("f"), TVar(1)), 2))

    def test_binders_shift_the_sought_index(self):
        # In fun x => x, variable 0 is bound and variable 1 is free.
        term = TLam("x", TVar(0))
        self.assertFalse(uses_var(term, 0))
        self.assertTrue(uses_var(TLam("x", TVar(1)), 0))

    def test_pi_checks_domain_at_the_same_level_and_codomain_one_deeper(self):
        term = TPi("x", TVar(0), TVar(0))
        # The domain mentions variable 0; the codomain's variable 0 is the binder.
        self.assertTrue(uses_var(term, 0))
        self.assertFalse(uses_var(TPi("x", TConst("Nat"), TVar(0)), 0))
        self.assertTrue(uses_var(TPi("x", TConst("Nat"), TVar(1)), 0))

    def test_eq_and_refl(self):
        self.assertTrue(uses_var(TEq(TVar(0), TConst("a"), TConst("b")), 0))
        self.assertTrue(uses_var(TEq(TConst("A"), TVar(1), TConst("b")), 1))
        self.assertFalse(uses_var(TEq(TConst("A"), TConst("a"), TConst("b")), 0))
        self.assertTrue(uses_var(TRefl(TConst("A"), TVar(0)), 0))
        self.assertFalse(uses_var(TRefl(TConst("A"), TConst("a")), 0))

    def test_j(self):
        base = [TConst("A"), TConst("m"), TConst("b"), TConst("x"), TConst("y"), TConst("p")]
        for position in range(6):
            fields = list(base)
            fields[position] = TVar(0)
            self.assertTrue(uses_var(TJ(*fields), 0))
        self.assertFalse(uses_var(TJ(*base), 0))

    def test_rejects_non_terms(self):
        with self.assertRaises(TypeError):
            uses_var("Nat", 0)


class SurfaceEqualityTests(unittest.TestCase):
    def test_positions_do_not_affect_equality(self):
        self.assertEqual(SName("Nat", 1, 4), SName("Nat"))
        self.assertEqual(SType(0, 3, 2), SType(0))

    def test_positions_do_affect_hashing_consistently(self):
        self.assertEqual(hash(SName("Nat", 1, 4)), hash(SName("Nat")))
        self.assertEqual(len({SName("Nat", 1, 4), SName("Nat", 9, 9)}), 1)

    def test_declaration_line_numbers_are_metadata(self):
        program_a = DataDecl("Nat", (), 0, (("zero", SName("Nat")),), line=1)
        program_b = DataDecl("Nat", (), 0, (("zero", SName("Nat")),), line=9)
        self.assertEqual(program_a, program_b)
        decl = DefDecl("x", SName("Nat"), SName("zero"), line=2)
        self.assertEqual(decl.line, 2)
        self.assertEqual(decl, DefDecl("x", SName("Nat"), SName("zero")))

    def test_different_surface_forms_are_not_equal(self):
        self.assertNotEqual(SName("Nat"), SType(0))

    def test_terms_are_frozen(self):
        with self.assertRaises(dataclasses.FrozenInstanceError):
            TVar(0).index = 1

    def test_surface_nodes_are_frozen(self):
        with self.assertRaises(dataclasses.FrozenInstanceError):
            SName("x").name = "y"

    def test_binder_names_are_part_of_term_equality(self):
        self.assertNotEqual(TPi("x", TConst("A"), TVar(0)), TPi("y", TConst("A"), TVar(0)))
        self.assertEqual(TPi("x", TConst("A"), TVar(0)), TPi("x", TConst("A"), TVar(0)))

    def test_surface_structures_compare_by_content(self):
        self.assertEqual(SPi("x", SName("Nat"), SName("x")), SPi("x", SName("Nat"), SName("x")))
        self.assertEqual(SLam("x", SName("x")), SLam("x", SName("x")))
        self.assertEqual(SApp(SName("f"), SName("a")), SApp(SName("f"), SName("a")))
        self.assertEqual(SEq(SName("A"), SName("x"), SName("y")), SEq(SName("A"), SName("x"), SName("y")))
        self.assertEqual(SRefl(SName("A"), SName("x")), SRefl(SName("A"), SName("x")))
        self.assertEqual(
            SJ(SName("A"), SName("m"), SName("b"), SName("x"), SName("y"), SName("p")),
            SJ(SName("A"), SName("m"), SName("b"), SName("x"), SName("y"), SName("p")),
        )


if __name__ == "__main__":
    unittest.main()
