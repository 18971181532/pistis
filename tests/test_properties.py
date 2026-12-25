"""Property-style tests: independent models, random round trips, algebraic laws."""

import random
import unittest

from pistis.errors import CheckError
from pistis.kernel import Context, check, check_source, check_term, resolve
from pistis.nbe import conv, eval_term, readback
from pistis.printer import format_surface, format_term
from pistis.parser import parse_expression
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
    shift,
    uses_var,
)
from tests.support import (
    BOOL_OPS,
    EQ,
    LIST_APPEND,
    NAT,
    NAT_PLUS,
    close,
    env_of,
    example_text,
    roundtrip_term,
)

# ---------------------------------------------------------------------------
# Independent helpers: canonical numeral and list terms
# ---------------------------------------------------------------------------


def numeral(n):
    """Canonical printed form of the closed Nat numeral ``n``."""
    if n == 0:
        return "zero"
    inner = numeral(n - 1)
    return "suc " + (inner if inner == "zero" else "(" + inner + ")")


def atom(text):
    """Parenthesise ``text`` when it is not an atom (safe as an argument)."""
    if text in ("zero", "true", "false") or text.startswith("(") or " " not in text:
        return text
    return "(" + text + ")"


def list_term(items):
    """Canonical printed form of a List Nat holding ``items`` in order."""
    text = "nil Nat"
    for item in reversed(items):
        text = "cons Nat %s (%s)" % (atom(numeral(item)), text)
    return text


def combined(*parts):
    return check_source("\n".join(example_text(part) for part in parts), "examples/combined.pst")


# ---------------------------------------------------------------------------
# Random syntax generators
# ---------------------------------------------------------------------------

SURFACE_NAMES = ("x", "y", "z", "Nat", "zero", "succ", "a", "b")
CORE_GLOBALS = (
    "Nat",
    "zero",
    "suc",
    "nat_elim",
    "Bool",
    "true",
    "false",
    "bool_elim",
    "List",
    "nil",
    "cons",
    "list_elim",
)
BINDERS = ("x", "y", "z", "_")


def gen_surface(rng, budget):
    if budget <= 0:
        if rng.random() < 0.2:
            return SType(rng.choice([0, 1, 2]))
        return SName(rng.choice(SURFACE_NAMES))
    kind = rng.randrange(8)
    if kind == 0:
        return SName(rng.choice(SURFACE_NAMES))
    if kind == 1:
        return SType(rng.choice([0, 1, 2]))
    if kind == 2:
        return SApp(gen_surface(rng, budget - 1), gen_surface(rng, budget - 1))
    if kind == 3:
        return SPi(
            rng.choice(BINDERS),
            gen_surface(rng, budget - 1),
            gen_surface(rng, budget - 1),
        )
    if kind == 4:
        return SLam(rng.choice(BINDERS), gen_surface(rng, budget - 1))
    if kind == 5:
        return SEq(
            gen_surface(rng, budget - 1),
            gen_surface(rng, budget - 1),
            gen_surface(rng, budget - 1),
        )
    if kind == 6:
        return SRefl(gen_surface(rng, budget - 1), gen_surface(rng, budget - 1))
    return SJ(*(gen_surface(rng, budget - 1) for _ in range(6)))


def gen_core(rng, budget, depth):
    if budget <= 0:
        roll = rng.random()
        if depth > 0 and roll < 0.55:
            return TVar(rng.randrange(depth))
        if roll < 0.7:
            return TType(rng.choice([0, 1, 2]))
        return TConst(rng.choice(CORE_GLOBALS))
    kind = rng.randrange(8)
    if kind == 0:
        return TApp(gen_core(rng, budget - 1, depth), gen_core(rng, budget - 1, depth))
    if kind == 1:
        return TPi(
            rng.choice(BINDERS),
            gen_core(rng, budget - 1, depth),
            gen_core(rng, budget - 1, depth + 1),
        )
    if kind == 2:
        return TLam(rng.choice(BINDERS), gen_core(rng, budget - 1, depth + 1))
    if kind == 3:
        return TEq(
            gen_core(rng, budget - 1, depth),
            gen_core(rng, budget - 1, depth),
            gen_core(rng, budget - 1, depth),
        )
    if kind == 4:
        return TRefl(
            gen_core(rng, budget - 1, depth),
            gen_core(rng, budget - 1, depth),
        )
    if kind == 5:
        return TJ(*(gen_core(rng, budget - 1, depth) for _ in range(6)))
    if kind == 6:
        return TApp(
            TConst("suc"),
            gen_core(rng, budget - 1, depth),
        )
    return gen_core(rng, 0, depth)


class ArithmeticModelTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.env = env_of(NAT_PLUS)

    def test_plus_matches_python_addition(self):
        for n in range(5):
            for m in range(5):
                with self.subTest(n=n, m=m):
                    self.assertEqual(
                        close(self.env, "plus (%s) (%s)" % (numeral(n), numeral(m))),
                        numeral(n + m),
                    )

    def test_nested_plus_sums_three_numbers(self):
        for a in range(3):
            for b in range(3):
                for c in range(3):
                    with self.subTest(a=a, b=b, c=c):
                        self.assertEqual(
                            close(
                                self.env,
                                "plus (%s) (plus (%s) (%s))"
                                % (numeral(a), numeral(b), numeral(c)),
                            ),
                            numeral(a + b + c),
                        )

    def test_plus_is_associative_on_numerals(self):
        for a in range(3):
            for b in range(3):
                for c in range(3):
                    with self.subTest(a=a, b=b, c=c):
                        left = close(
                            self.env,
                            "plus (plus (%s) (%s)) (%s)"
                            % (numeral(a), numeral(b), numeral(c)),
                        )
                        right = close(
                            self.env,
                            "plus (%s) (plus (%s) (%s))"
                            % (numeral(a), numeral(b), numeral(c)),
                        )
                        self.assertEqual(left, right)
                        self.assertEqual(left, numeral(a + b + c))

    def test_plus_with_zero_is_neutral(self):
        for n in range(6):
            with self.subTest(n=n):
                self.assertEqual(
                    close(self.env, "plus (%s) zero" % numeral(n)),
                    numeral(n),
                )
                self.assertEqual(
                    close(self.env, "plus zero (%s)" % numeral(n)),
                    numeral(n),
                )

    def test_equality_type_is_inhabited_exactly_for_equal_numerals(self):
        base = env_of(NAT)
        for n in range(5):
            for m in range(5):
                with self.subTest(n=n, m=m):
                    text = "def p%d_%d : Eq Nat (%s) (%s) := refl Nat (%s)" % (
                        n,
                        m,
                        numeral(n),
                        numeral(m),
                        numeral(n),
                    )
                    if n == m:
                        env = check_source(text, "<prop>", base)
                        self.assertTrue(env.has("p%d_%d" % (n, m)))
                    else:
                        with self.assertRaises(CheckError) as caught:
                            check_source(text, "<prop>", base)
                        self.assertIn("which is not", caught.exception.message)


class BooleanModelTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.env = env_of(BOOL_OPS)

    def test_not_matches_python(self):
        for value in ("true", "false"):
            expected = "false" if value == "true" else "true"
            with self.subTest(value=value):
                self.assertEqual(close(self.env, "not " + value), expected)

    def test_double_negation_matches_python(self):
        for value in ("true", "false"):
            with self.subTest(value=value):
                self.assertEqual(close(self.env, "not (not %s)" % value), value)

    def test_and_or_match_python(self):
        for a in ("true", "false"):
            for b in ("true", "false"):
                with self.subTest(a=a, b=b):
                    expected_and = "true" if (a == "true" and b == "true") else "false"
                    expected_or = "true" if (a == "true" or b == "true") else "false"
                    self.assertEqual(close(self.env, "and %s %s" % (a, b)), expected_and)
                    self.assertEqual(close(self.env, "or %s %s" % (a, b)), expected_or)

    def test_every_boolean_function_table_is_decided(self):
        for name, python_op in (("and", lambda a, b: a and b), ("or", lambda a, b: a or b)):
            for a in (True, False):
                for b in (True, False):
                    text = "(%s) (%s)" % (
                        "true" if a else "false",
                        "true" if b else "false",
                    )
                    expected = "true" if python_op(a, b) else "false"
                    with self.subTest(name=name, a=a, b=b):
                        self.assertEqual(close(self.env, "%s %s" % (name, text)), expected)


class TheoremNormalizationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.nat = check_source(example_text("nat.pst"), "examples/nat.pst")
        cls.nat_list = combined("nat.pst", "list.pst")
        cls.bool = check_source(example_text("bool.pst"), "examples/bool.pst")
        cls.nat_bool_logic = check_source(
            example_text("nat.pst")
            + "\ndata Bool : Type 0 where\n  | false : Bool\n  | true : Bool\n"
            + example_text("logic.pst"),
            "examples/logic-combined.pst",
        )

    def test_plus_comm_computes_to_refl(self):
        for n in range(4):
            for m in range(4):
                with self.subTest(n=n, m=m):
                    self.assertEqual(
                        close(
                            self.nat,
                            "plus_comm (%s) (%s)" % (numeral(n), numeral(m)),
                        ),
                        "refl Nat " + atom(numeral(n + m)),
                    )

    def test_plus_assoc_computes_to_refl(self):
        for a, b, c in ((0, 0, 0), (1, 2, 0), (2, 1, 3), (3, 3, 3)):
            with self.subTest(a=a, b=b, c=c):
                self.assertEqual(
                    close(
                        self.nat,
                        "plus_assoc (%s) (%s) (%s)"
                        % (numeral(a), numeral(b), numeral(c)),
                    ),
                    "refl Nat " + atom(numeral(a + b + c)),
                )

    def test_plus_zero_and_plus_suc_compute(self):
        for n in range(4):
            with self.subTest(n=n):
                self.assertEqual(
                    close(self.nat, "plus_zero (%s)" % numeral(n)),
                    "refl Nat " + atom(numeral(n)),
                )
                for m in range(3):
                    self.assertEqual(
                        close(
                            self.nat,
                            "plus_suc (%s) (%s)" % (numeral(n), numeral(m)),
                        ),
                        "refl Nat " + atom(numeral(n + m + 1)),
                    )

    def test_append_computes_concatenation(self):
        samples = [[], [0], [1, 2], [3, 1, 0]]
        for left in samples:
            for right in samples:
                with self.subTest(left=left, right=right):
                    text = "append Nat (%s) (%s)" % (list_term(left), list_term(right))
                    self.assertEqual(close(self.nat_list, text), list_term(left + right))

    def test_append_nil_computes_to_refl(self):
        for items in ([], [0], [1, 2], [2, 0, 1]):
            with self.subTest(items=items):
                self.assertEqual(
                    close(self.nat_list, "append_nil Nat (%s)" % list_term(items)),
                    "refl (List Nat) " + atom(list_term(items)),
                )

    def test_append_assoc_computes_to_refl(self):
        cases = [([], [], []), ([0], [], []), ([], [0], []), ([1, 2], [0], [3])]
        for xs, ys, zs in cases:
            expected = list_term(xs + ys + zs)
            with self.subTest(xs=xs, ys=ys, zs=zs):
                self.assertEqual(
                    close(
                        self.nat_list,
                        "append_assoc Nat (%s) (%s) (%s)"
                        % (list_term(xs), list_term(ys), list_term(zs)),
                    ),
                    "refl (List Nat) " + atom(expected),
                )

    def test_boolean_theorems_compute_to_refl(self):
        for a in ("true", "false"):
            for b in ("true", "false"):
                with self.subTest(a=a, b=b):
                    expected = "true" if (a == "true" and b == "true") else "false"
                    self.assertEqual(
                        close(self.bool, "and_comm %s %s" % (a, b)),
                        "refl Bool " + expected,
                    )
                    self.assertEqual(
                        close(self.bool, "not_not %s" % a),
                        "refl Bool " + a,
                    )

    def test_equality_combinators_compute_to_refl(self):
        for text in (
            "eq_sym Nat zero zero (refl Nat zero)",
            "eq_trans Nat zero zero zero (refl Nat zero) (refl Nat zero)",
            "cong_suc zero zero (refl Nat zero)",
        ):
            with self.subTest(text=text):
                result = close(self.nat, text)
                self.assertTrue(result.startswith("refl Nat "), result)

    def test_product_eta_computes_to_refl(self):
        text = "pair_fst_snd Nat Bool (pair Nat Bool zero false)"
        self.assertEqual(
            close(self.nat_bool_logic, text),
            "refl (Prod Nat Bool) (pair Nat Bool zero false)",
        )


class PrintingProperties(unittest.TestCase):
    def test_random_surface_expressions_round_trip(self):
        rng = random.Random(2026)
        for index in range(150):
            surface = gen_surface(rng, 3)
            with self.subTest(index=index):
                text = format_surface(surface)
                self.assertEqual(parse_expression(text, "<prop>"), surface)
                self.assertEqual(format_surface(parse_expression(text, "<prop>")), text)

    def test_random_core_terms_round_trip(self):
        rng = random.Random(31415)
        env = env_of(NAT, BOOL_OPS, LIST_APPEND, EQ)
        for index in range(120):
            term = gen_core(rng, 3, 0)
            with self.subTest(index=index):
                roundtrip_term(env, term)

    def test_round_trip_does_not_depend_on_binder_names(self):
        env = env_of(NAT, BOOL_OPS, LIST_APPEND, EQ)
        rng = random.Random(7)
        for index in range(60):
            term = gen_core(rng, 2, 0)
            with self.subTest(index=index):
                text = format_term(term)
                parsed = parse_expression(text, "<prop>")
                core = resolve(env, parsed, ())
                again = format_term(core)
                self.assertEqual(again, text)

    def test_shift_raises_variables_and_keeps_others(self):
        rng = random.Random(999)
        for index in range(80):
            term = gen_core(rng, 2, 0)
            for k in (1, 2, 3):
                shifted = shift(term, k)
                for i in range(7):
                    with self.subTest(index=index, k=k, i=i):
                        expected = i >= k and uses_var(term, i - k)
                        self.assertEqual(uses_var(shifted, i), expected)

    def test_shift_is_additive(self):
        rng = random.Random(1000)
        for index in range(80):
            term = gen_core(rng, 2, 0)
            with self.subTest(index=index):
                self.assertEqual(shift(shift(term, 2), 3), shift(term, 5))
                self.assertEqual(shift(shift(term, 1), 1), shift(term, 2))
                self.assertIs(shift(term, 0), term)

    def test_shift_by_zero_returns_the_same_object(self):
        term = TApp(TConst("suc"), TVar(0))
        self.assertIs(shift(term, 0), term)

    def test_format_print_is_stable(self):
        # Printing a term and reparsing it must always yield the same text.
        rng = random.Random(4242)
        env = env_of(NAT, BOOL_OPS, LIST_APPEND, EQ)
        for index in range(50):
            term = gen_core(rng, 3, 0)
            with self.subTest(index=index):
                first = format_term(term)
                core = resolve(env, parse_expression(first, "<prop>"), ())
                self.assertEqual(format_term(core), first)


class ConversionProperties(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.env = env_of(
            NAT_PLUS,
            BOOL_OPS,
            LIST_APPEND,
            EQ,
            "def id : Nat -> Nat := fun x => x\n"
            "def eta_id : Nat -> Nat := fun x => id x\n"
            "def const : Nat -> Nat := fun x => zero\n",
        )
        texts = [
            "zero",
            "suc zero",
            "suc (suc zero)",
            "plus zero zero",
            "plus",
            "plus zero",
            "true",
            "false",
            "not true",
            "not false",
            "Nat",
            "Nat -> Nat",
            "cons Nat",
            "nil Nat",
            "append Nat",
        ]
        values = []
        for text in texts:
            core, _ty = check_term(cls.env, text)
            values.append((text, eval_term(cls.env.world, (), core)))
        for name in ("id", "eta_id", "const"):
            values.append((name, cls.env.entries[name].body_value))
        cls.named_values = values
        cls.values = [value for _name, value in values]
        cls.matrix = [
            [conv(cls.env.world, a, b) for b in cls.values] for a in cls.values
        ]

    def test_reflexivity(self):
        for i, (name, _value) in enumerate(self.named_values):
            with self.subTest(name=name):
                self.assertTrue(self.matrix[i][i])

    def test_symmetry(self):
        size = len(self.values)
        for i in range(size):
            for j in range(size):
                with self.subTest(i=i, j=j):
                    self.assertEqual(self.matrix[i][j], self.matrix[j][i])

    def test_transitivity(self):
        size = len(self.values)
        for i in range(size):
            for j in range(size):
                if not self.matrix[i][j]:
                    continue
                for k in range(size):
                    if self.matrix[j][k]:
                        with self.subTest(i=i, j=j, k=k):
                            self.assertTrue(self.matrix[i][k])

    def test_expected_equalities(self):
        index = {name: i for i, (name, _value) in enumerate(self.named_values)}
        self.assertTrue(self.matrix[index["zero"]][index["plus zero zero"]])
        self.assertTrue(self.matrix[index["true"]][index["not false"]])
        self.assertTrue(self.matrix[index["false"]][index["not true"]])
        self.assertTrue(self.matrix[index["id"]][index["eta_id"]])

    def test_expected_inequalities(self):
        index = {name: i for i, (name, _value) in enumerate(self.named_values)}
        for left, right in (
            ("zero", "suc zero"),
            ("suc zero", "suc (suc zero)"),
            ("true", "false"),
            ("id", "const"),
            ("id", "zero"),
            ("Nat", "Nat -> Nat"),
            ("plus", "plus zero"),
            ("cons Nat", "nil Nat"),
        ):
            with self.subTest(left=left, right=right):
                self.assertFalse(self.matrix[index[left]][index[right]])

    def test_distinct_numerals_are_distinct_values(self):
        numerals = [
            ("num%d" % n, eval_term(self.env.world, (), check_term(self.env, numeral(n))[0]))
            for n in range(4)
        ]
        for i, (name_a, a) in enumerate(numerals):
            for j, (name_b, b) in enumerate(numerals):
                with self.subTest(a=name_a, b=name_b):
                    self.assertEqual(i == j, conv(self.env.world, a, b))


class TypePreservationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.env = combined("nat.pst", "list.pst", "bool.pst")
        cls.terms = [
            "plus_comm zero (suc zero)",
            "plus_assoc (suc zero) zero (suc zero)",
            "append_assoc Nat (nil Nat) (nil Nat) (nil Nat)",
            "append_nil Nat (cons Nat zero (nil Nat))",
            "not_not true",
            "and_comm true false",
            "cong_suc zero zero (refl Nat zero)",
            "eq_sym Nat zero zero (refl Nat zero)",
            "J Nat (fun a b _ => Eq Nat a b) (fun a => refl Nat a) zero zero (refl Nat zero)",
            "plus (suc zero) (suc (suc zero))",
        ]

    def test_normal_forms_keep_their_type(self):
        for text in self.terms:
            with self.subTest(text=text):
                core, ty = check_term(self.env, text)
                value = eval_term(self.env.world, (), core)
                normal_text = format_term(readback(self.env.world, value, 0, unfold=True))
                _core2, ty2 = check_term(self.env, normal_text)
                self.assertTrue(
                    conv(self.env.world, ty, ty2),
                    "%r has type %s but its normal form %r has type %s"
                    % (
                        text,
                        format_term(readback(self.env.world, ty, 0)),
                        normal_text,
                        format_term(readback(self.env.world, ty2, 0)),
                    ),
                )

    def test_proof_terms_normalize_to_refl(self):
        for text in self.terms[:9]:
            with self.subTest(text=text):
                core, _ty = check_term(self.env, text)
                value = eval_term(self.env.world, (), core)
                normal_text = format_term(readback(self.env.world, value, 0, unfold=True))
                self.assertTrue(normal_text.startswith("refl "), normal_text)

    def test_definition_bodies_are_well_typed_terms(self):
        for name in ("plus", "append", "not", "and", "plus_comm", "append_assoc"):
            entry = self.env.entries[name]
            with self.subTest(name=name):
                text = format_term(entry.body_core)
                core = resolve(self.env, parse_expression(text, "<prop>"), ())
                check(self.env, Context(), core, entry.type_value, "the reparsed body")
                self.assertTrue(
                    conv(
                        self.env.world,
                        eval_term(self.env.world, (), core),
                        entry.body_value,
                    )
                )


if __name__ == "__main__":
    unittest.main()
