"""Tests for evaluation, conversion and readback in pistis.nbe."""

import unittest

from pistis.errors import InternalError
from pistis.kernel import check_term
from pistis.nbe import (
    Closure,
    CtorMeta,
    DataMeta,
    ElimMeta,
    HConst,
    HDef,
    HVar,
    VCtor,
    VData,
    VEq,
    VLam,
    VNeutral,
    VPi,
    VRefl,
    VType,
    World,
    apply_closure,
    conv,
    eval_term,
    force_whnf,
    fresh_variable,
    readback,
    vapp,
)
from pistis.printer import format_term
from pistis.syntax import (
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
from tests.support import BOOL_OPS, EQ, LIST_APPEND, NAT, NAT_PLUS, close, env_of


def nat_world():
    world = World()
    world.add_data(DataMeta("Nat", 0))
    world.add_ctor(CtorMeta("zero", "Nat", 0, 0))
    world.add_ctor(CtorMeta("suc", "Nat", 0, 1))
    world.add_elim(ElimMeta("nat_elim", "Nat", 0, ("zero", "suc"), ((), (True,))))
    return world


def pair_world():
    world = World()
    world.add_data(DataMeta("Nat", 0))
    world.add_ctor(CtorMeta("zero", "Nat", 0, 0))
    world.add_data(DataMeta("Pair", 1))
    world.add_ctor(CtorMeta("mk", "Pair", 1, 1))
    world.add_elim(ElimMeta("pair_elim", "Pair", 1, ("mk",), ((False,),)))
    return world


class MetaTests(unittest.TestCase):
    def test_ctor_arity_includes_parameters(self):
        self.assertEqual(CtorMeta("cons", "List", 1, 2).arity, 3)
        self.assertEqual(CtorMeta("nil", "List", 1, 0).arity, 1)

    def test_elim_arity_includes_parameters_and_target(self):
        meta = ElimMeta("nat_elim", "Nat", 0, ("zero", "suc"), ((), (True,)))
        self.assertEqual(meta.arity, 4)
        meta = ElimMeta("list_elim", "List", 1, ("nil", "cons"), ((), (False, True)))
        self.assertEqual(meta.arity, 5)

    def test_ctor_index(self):
        meta = ElimMeta("nat_elim", "Nat", 0, ("zero", "suc"), ((), (True,)))
        self.assertEqual(meta.ctor_index("zero"), 0)
        self.assertEqual(meta.ctor_index("suc"), 1)
        self.assertIsNone(meta.ctor_index("other"))

    def test_world_registries(self):
        world = nat_world()
        self.assertIn("Nat", world.datas)
        self.assertIn("suc", world.ctors)
        self.assertIn("nat_elim", world.elims)
        self.assertEqual(world.def_values, {})


class EvaluationTests(unittest.TestCase):
    def setUp(self):
        self.world = nat_world()

    def test_variables_look_up_the_environment(self):
        value = eval_term(self.world, (VType(0), VCtor("Nat", "zero", (), ())), TVar(1))
        self.assertEqual(value, VCtor("Nat", "zero", (), ()))
        self.assertEqual(eval_term(self.world, (VType(0),), TVar(0)), VType(0))

    def test_out_of_range_variable_is_internal(self):
        with self.assertRaises(InternalError) as caught:
            eval_term(self.world, (), TVar(0))
        self.assertIn("out of range", caught.exception.message)

    def test_types_evaluate_to_vtype(self):
        self.assertEqual(eval_term(self.world, (), TType(2)), VType(2))

    def test_unknown_constant_is_internal(self):
        with self.assertRaises(InternalError) as caught:
            eval_term(self.world, (), TConst("mystery"))
        self.assertIn("unknown global constant", caught.exception.message)

    def test_zero_argument_constructor_is_a_value(self):
        self.assertEqual(eval_term(self.world, (), TConst("zero")), VCtor("Nat", "zero", (), ()))

    def test_saturated_constructor_is_a_value(self):
        term = TApp(TConst("suc"), TConst("zero"))
        self.assertEqual(
            eval_term(self.world, (), term),
            VCtor("Nat", "suc", (), (VCtor("Nat", "zero", (), ()),)),
        )

    def test_partial_constructor_stays_neutral(self):
        world = pair_world()
        # mk has arity 2 (one parameter, one argument); one argument is not enough.
        value = eval_term(world, (), TApp(TConst("mk"), TConst("Nat")))
        self.assertIsInstance(value, VNeutral)
        self.assertEqual(value.spine, (VData("Nat", ()),))

    def test_partial_eliminator_stays_neutral(self):
        term = TApp(TConst("nat_elim"), TConst("zero"))
        self.assertIsInstance(eval_term(self.world, (), term), VNeutral)

    def test_lambda_is_a_closure(self):
        value = eval_term(self.world, (), TLam("x", TVar(0)))
        self.assertIsInstance(value, VLam)
        self.assertEqual(value.name, "x")

    def test_pi_evaluates_its_domain(self):
        value = eval_term(self.world, (), TPi("x", TType(0), TType(0)))
        self.assertIsInstance(value, VPi)
        self.assertEqual(value.dom, VType(0))

    def test_beta_reduction(self):
        term = TApp(TLam("x", TApp(TConst("suc"), TVar(0))), TConst("zero"))
        value = eval_term(self.world, (), term)
        self.assertEqual(value, VCtor("Nat", "suc", (), (VCtor("Nat", "zero", (), ()),)))

    def test_closure_extends_the_environment(self):
        # The body is z y where z is the new argument and y comes from the closure.
        closure = Closure((VType(1),), TApp(TVar(0), TVar(1)), "x")
        identity = VLam("a", Closure((), TVar(0), "a"))
        self.assertEqual(apply_closure(self.world, closure, identity), VType(1))

    def test_eq_and_refl_evaluate_to_values(self):
        zero = VCtor("Nat", "zero", (), ())
        self.assertEqual(
            eval_term(self.world, (), TEq(TConst("Nat"), TConst("zero"), TConst("zero"))),
            VEq(VData("Nat", ()), zero, zero),
        )
        self.assertEqual(
            eval_term(self.world, (), TRefl(TConst("Nat"), TConst("zero"))),
            VRefl(VData("Nat", ()), zero),
        )

    def test_vapp_on_non_function_is_internal(self):
        with self.assertRaises(InternalError) as caught:
            vapp(self.world, VType(0), VType(0))
        self.assertIn("non-function", caught.exception.message)

    def test_unfolding_a_definition_applies_its_spine(self):
        env = env_of(NAT_PLUS)
        value = eval_term(env.world, (), TLam("x", TApp(TConst("plus"), TVar(0))))
        self.assertIsInstance(value, VLam)


class IotaTests(unittest.TestCase):
    def test_plus_on_zero(self):
        env = env_of(NAT_PLUS)
        self.assertEqual(close(env, "plus zero (suc zero)"), "suc zero")

    def test_plus_recursive_step(self):
        env = env_of(NAT_PLUS)
        self.assertEqual(close(env, "plus (suc zero) (suc zero)"), "suc (suc zero)")

    def test_partial_eliminator_is_a_neutral_function(self):
        env = env_of(NAT_PLUS)
        core, ty = check_term(env, "nat_elim (fun _ => Nat) zero (fun k ih => suc ih)")
        self.assertEqual(format_term(readback(env.world, ty, 0)), "Nat -> Nat")
        value = eval_term(env.world, (), core)
        self.assertIsInstance(value, VNeutral)

    def test_parameterised_eliminator_reduces(self):
        env = env_of(NAT, LIST_APPEND)
        self.assertEqual(
            close(env, "append Nat (nil Nat) (cons Nat zero (nil Nat))"),
            "cons Nat zero (nil Nat)",
        )

    def test_parameterised_eliminator_passes_induction_hypotheses(self):
        env = env_of(NAT, LIST_APPEND)
        xs = "cons Nat zero (nil Nat)"
        ys = "cons Nat (suc zero) (nil Nat)"
        self.assertEqual(
            close(env, "append Nat (%s) (%s)" % (xs, ys)),
            "cons Nat zero (cons Nat (suc zero) (nil Nat))",
        )

    def test_bool_eliminator(self):
        env = env_of(BOOL_OPS)
        self.assertEqual(close(env, "not true"), "false")
        self.assertEqual(close(env, "not (not true)"), "true")
        self.assertEqual(close(env, "and true false"), "false")
        self.assertEqual(close(env, "or false true"), "true")

    def test_partial_eliminator_stays_neutral_and_reads_back(self):
        env = env_of(NAT)
        core, ty = check_term(env, "nat_elim (fun _ => Nat) zero")
        self.assertEqual(
            format_term(readback(env.world, ty, 0)),
            "(Nat -> Nat -> Nat) -> Nat -> Nat",
        )
        value = eval_term(env.world, (), core)
        self.assertEqual(
            format_term(readback(env.world, value, 0)),
            "nat_elim (fun _ => Nat) zero",
        )


class JTests(unittest.TestCase):
    def test_j_on_refl_computes_the_base_case(self):
        env = env_of(NAT, EQ)
        core, _ty = check_term(
            env,
            "J Nat (fun a b _ => Nat) (fun a => zero) zero zero (refl Nat zero)",
        )
        value = eval_term(env.world, (), core)
        self.assertEqual(format_term(readback(env.world, value, 0)), "zero")

    def test_j_with_a_dependent_motive(self):
        env = env_of(NAT, EQ)
        text = "J Nat (fun a b _ => Eq Nat a b) (fun a => refl Nat a) zero zero (refl Nat zero)"
        core, _ty = check_term(env, text)
        value = eval_term(env.world, (), core)
        self.assertEqual(format_term(readback(env.world, value, 0)), "refl Nat zero")

    def test_j_stuck_on_a_variable_reads_back_as_j(self):
        env = env_of(
            NAT,
            EQ,
            "def sym : (A : Type 0) -> (x : A) -> (y : A) -> Eq A x y -> Eq A y x :=\n"
            "  fun A x y p => J A (fun a b _ => Eq A b a) (fun a => refl A a) x y p\n",
        )
        value = env.entries["sym"].body_value
        term = readback(env.world, value, 0)
        self.assertEqual(
            format_term(term),
            "fun A x y p => J A (fun a b _ => Eq A b a) (fun a => refl A a) x y p",
        )

    def test_j_does_not_reduce_when_the_endpoints_disagree(self):
        world = nat_world()
        term = TJ(
            TConst("Nat"),
            TLam("a", TLam("b", TLam("_", TConst("Nat")))),
            TLam("a", TVar(0)),
            TConst("zero"),
            TApp(TConst("suc"), TConst("zero")),
            TRefl(TConst("Nat"), TConst("zero")),
        )
        value = eval_term(world, (), term)
        self.assertIsInstance(value, VNeutral)
        self.assertEqual(value.head, HConst("J"))
        self.assertEqual(readback(world, value, 0), term)

    def test_j_stuck_because_proof_is_not_refl(self):
        world = nat_world()
        neutral = VNeutral(HVar(0), ())
        result = eval_term(
            world,
            (neutral,),
            TJ(
                TConst("Nat"),
                TLam("a", TLam("b", TLam("_", TType(0)))),
                TLam("a", TVar(0)),
                TConst("zero"),
                TConst("zero"),
                TVar(0),
            ),
        )
        self.assertIsInstance(result, VNeutral)
        self.assertEqual(result.head, HConst("J"))
        self.assertEqual(len(result.spine), 6)


class ForceWhnfTests(unittest.TestCase):
    def test_unfolds_a_definition_chain(self):
        world = nat_world()
        zero = VCtor("Nat", "zero", (), ())
        world.add_def("a", zero)
        world.add_def("b", VNeutral(HDef("a"), ()))
        self.assertEqual(force_whnf(world, VNeutral(HDef("b"), ())), zero)

    def test_applies_arguments_while_unfolding(self):
        world = nat_world()
        world.add_def("id", VLam("x", Closure((), TVar(0), "x")))
        value = force_whnf(world, VNeutral(HDef("id"), (VType(0),)))
        self.assertEqual(value, VType(0))

    def test_non_definition_values_are_returned_unchanged(self):
        world = nat_world()
        value = VNeutral(HVar(0), ())
        self.assertIs(force_whnf(world, value), value)

    def test_unknown_definition_is_internal(self):
        world = nat_world()
        with self.assertRaises(InternalError) as caught:
            force_whnf(world, VNeutral(HDef("ghost"), ()))
        self.assertIn("unknown definition", caught.exception.message)

    def test_unfolding_must_terminate(self):
        world = nat_world()
        world.add_def("loop", VNeutral(HDef("loop"), ()))
        with self.assertRaises(InternalError) as caught:
            force_whnf(world, VNeutral(HDef("loop"), ()))
        self.assertIn("did not terminate", caught.exception.message)


class ConversionTests(unittest.TestCase):
    def setUp(self):
        self.world = nat_world()
        self.zero = VCtor("Nat", "zero", (), ())
        self.one = VCtor("Nat", "suc", (), (self.zero,))

    def test_types(self):
        self.assertTrue(conv(self.world, VType(0), VType(0)))
        self.assertFalse(conv(self.world, VType(0), VType(1)))
        self.assertFalse(conv(self.world, VType(0), self.zero))

    def test_constructors(self):
        self.assertTrue(conv(self.world, self.zero, self.zero))
        self.assertTrue(conv(self.world, self.one, VCtor("Nat", "suc", (), (self.zero,))))
        self.assertFalse(conv(self.world, self.zero, self.one))
        self.assertFalse(conv(self.world, self.one, VCtor("Nat", "suc", (), (self.one,))))

    def test_data_types_compare_parameters(self):
        one = VData("Nat", ())
        self.assertTrue(conv(self.world, one, VData("Nat", ())))
        self.assertFalse(conv(self.world, one, VData("Bool", ())))
        self.assertTrue(conv(self.world, VData("List", (one,)), VData("List", (one,))))
        self.assertFalse(conv(self.world, VData("List", (one,)), VData("List", ())))

    def test_eq_values(self):
        a = VEq(VData("Nat", ()), self.zero, self.one)
        b = VEq(VData("Nat", ()), self.zero, self.one)
        c = VEq(VData("Nat", ()), self.zero, self.zero)
        self.assertTrue(conv(self.world, a, b))
        self.assertFalse(conv(self.world, a, c))

    def test_refl_values(self):
        a = VRefl(VData("Nat", ()), self.zero)
        self.assertTrue(conv(self.world, a, VRefl(VData("Nat", ()), self.zero)))
        self.assertFalse(conv(self.world, a, VRefl(VData("Nat", ()), self.one)))

    def test_neutrals_compare_head_and_spine(self):
        x = VNeutral(HVar(0), ())
        y = VNeutral(HVar(1), ())
        self.assertTrue(conv(self.world, x, VNeutral(HVar(0), ())))
        self.assertFalse(conv(self.world, x, y))
        self.assertFalse(conv(self.world, x, VNeutral(HVar(0), (self.zero,))))
        self.assertTrue(
            conv(
                self.world,
                VNeutral(HVar(0), (self.zero,)),
                VNeutral(HVar(0), (self.zero,)),
            )
        )

    def test_different_heads_do_not_convert(self):
        self.assertFalse(conv(self.world, VNeutral(HVar(0), ()), VNeutral(HConst("zero"), ())))

    def test_pi_compares_domains_and_codomains(self):
        base = TConst("Nat")
        left = VPi("x", VData("Nat", ()), Closure((), base, "x"))
        right = VPi("y", VData("Nat", ()), Closure((), base, "y"))
        self.assertTrue(conv(self.world, left, right))
        other = VPi("x", VType(0), Closure((), base, "x"))
        self.assertFalse(conv(self.world, left, other))
        dependent = VPi("x", VData("Nat", ()), Closure((), TVar(0), "x"))
        self.assertFalse(conv(self.world, left, dependent))

    def test_pi_codomain_uses_a_fresh_variable(self):
        # (x : Nat) -> Nat and (x : Nat) -> x are different, but the comparison
        # must still be stable across repeated calls.
        left = VPi("x", VData("Nat", ()), Closure((), TConst("Nat"), "x"))
        dependent = VPi("x", VData("Nat", ()), Closure((), TVar(0), "x"))
        self.assertFalse(conv(self.world, left, dependent))
        self.assertFalse(conv(self.world, dependent, left))

    def test_eta_for_a_lambda_against_a_neutral(self):
        function = VNeutral(HVar(7), ())
        eta = VLam("x", Closure((function,), TApp(TVar(1), TVar(0)), "x"))
        self.assertTrue(conv(self.world, eta, function))
        self.assertTrue(conv(self.world, function, eta))

    def test_identity_lambda_is_not_eta_equal_to_an_arbitrary_variable(self):
        identity = VLam("x", Closure((), TVar(0), "x"))
        function = VNeutral(HVar(7), ())
        self.assertFalse(conv(self.world, identity, function))

    def test_eta_between_two_lambdas(self):
        left = VLam("x", Closure((), TApp(TConst("suc"), TVar(0)), "x"))
        right = VLam("y", Closure((), TApp(TConst("suc"), TVar(0)), "y"))
        self.assertTrue(conv(self.world, left, right))

    def test_eta_distinguishes_different_functions(self):
        left = VLam("x", Closure((), TVar(0), "x"))
        right = VLam("x", Closure((), TConst("zero"), "x"))
        self.assertFalse(conv(self.world, left, right))

    def test_pi_and_lambda_never_convert(self):
        pi = VPi("x", VData("Nat", ()), Closure((), TConst("Nat"), "x"))
        lam = VLam("x", Closure((), TConst("zero"), "x"))
        self.assertFalse(conv(self.world, pi, lam))
        self.assertFalse(conv(self.world, lam, pi))

    def test_lambda_against_non_function_is_false(self):
        lam = VLam("x", Closure((), TVar(0), "x"))
        self.assertFalse(conv(self.world, lam, self.zero))

    def test_conversion_is_reflexive_and_symmetric_on_examples(self):
        samples = [
            self.zero,
            self.one,
            VData("Nat", ()),
            VNeutral(HVar(1), (self.zero,)),
            VRefl(VData("Nat", ()), self.zero),
            VEq(VData("Nat", ()), self.zero, self.one),
        ]
        for value in samples:
            self.assertTrue(conv(self.world, value, value))
            for other in samples:
                self.assertEqual(
                    conv(self.world, value, other),
                    conv(self.world, other, value),
                )

    def test_fresh_variables_are_distinct_neutrals(self):
        first = fresh_variable()
        second = fresh_variable()
        self.assertIsInstance(first, VNeutral)
        self.assertNotEqual(first.head, second.head)
        self.assertFalse(conv(self.world, first, second))


class ReadbackTests(unittest.TestCase):
    def setUp(self):
        self.world = nat_world()
        self.zero = VCtor("Nat", "zero", (), ())
        self.one = VCtor("Nat", "suc", (), (self.zero,))

    def test_type(self):
        self.assertEqual(readback(self.world, VType(0)), TType(0))

    def test_constructor_without_parameters(self):
        self.assertEqual(readback(self.world, self.one), TApp(TConst("suc"), TConst("zero")))

    def test_data_without_parameters(self):
        self.assertEqual(readback(self.world, VData("Nat", ())), TConst("Nat"))

    def test_lambda_uses_the_binder_at_the_current_depth(self):
        value = VLam("x", Closure((), TVar(0), "x"))
        self.assertEqual(readback(self.world, value), TLam("x", TVar(0)))

    def test_pi_reads_back_dependent_and_non_dependent(self):
        dep = VPi("x", VData("Nat", ()), Closure((), TVar(0), "x"))
        self.assertEqual(readback(self.world, dep), TPi("x", TConst("Nat"), TVar(0)))
        nondep = VPi("x", VData("Nat", ()), Closure((), TConst("Nat"), "x"))
        self.assertEqual(readback(self.world, nondep), TPi("x", TConst("Nat"), TConst("Nat")))

    def test_pi_at_depth_names_bound_variables_by_index(self):
        value = VPi("x", VData("Nat", ()), Closure((), TVar(0), "x"))
        term = readback(self.world, value, depth=2)
        self.assertEqual(term, TPi("x", TConst("Nat"), TVar(0)))

    def test_eq_and_refl(self):
        self.assertEqual(
            readback(self.world, VEq(VData("Nat", ()), self.zero, self.one)),
            TEq(TConst("Nat"), TConst("zero"), TApp(TConst("suc"), TConst("zero"))),
        )
        self.assertEqual(
            readback(self.world, VRefl(VData("Nat", ()), self.zero)),
            TRefl(TConst("Nat"), TConst("zero")),
        )

    def test_free_variable_at_the_top_level_is_an_error(self):
        with self.assertRaises(InternalError) as caught:
            readback(self.world, VNeutral(HVar(0), ()))
        self.assertIn("free variable", caught.exception.message)

    def test_bound_variable_becomes_a_de_bruijn_index(self):
        self.assertEqual(readback(self.world, VNeutral(HVar(0), ()), depth=1), TVar(0))
        self.assertEqual(readback(self.world, VNeutral(HVar(1), ()), depth=3), TVar(1))

    def test_neutral_application(self):
        value = VNeutral(HConst("nat_elim"), (VType(0), self.zero))
        term = readback(self.world, value)
        self.assertEqual(term, TApp(TApp(TConst("nat_elim"), TType(0)), TConst("zero")))

    def test_j_neutral_reads_back_as_j_when_saturated(self):
        value = VNeutral(
            HConst("J"),
            tuple(VNeutral(HVar(level), ()) for level in range(6)),
        )
        term = readback(self.world, value, depth=6)
        self.assertIsInstance(term, TJ)

    def test_j_neutral_with_fewer_than_six_arguments_is_not_a_tj(self):
        value = VNeutral(HConst("J"), (VNeutral(HVar(0), ()),))
        term = readback(self.world, value, depth=1)
        self.assertEqual(term, TApp(TConst("J"), TVar(0)))

    def test_j_neutral_with_extra_arguments_keeps_the_remainder(self):
        spine = tuple(VNeutral(HVar(level), ()) for level in range(7))
        term = readback(self.world, VNeutral(HConst("J"), spine), depth=7)
        self.assertIsInstance(term, TApp)
        self.assertIsInstance(term.fn, TJ)
        self.assertEqual(term.arg, TVar(0))

    def test_definition_head_stays_named_by_default(self):
        world = nat_world()
        world.add_def("one", self.one)
        value = VNeutral(HDef("one"), ())
        self.assertEqual(readback(world, value), TConst("one"))

    def test_definition_head_unfolds_on_request(self):
        world = nat_world()
        world.add_def("one", self.one)
        value = VNeutral(HDef("one"), ())
        self.assertEqual(
            readback(world, value, 0, unfold=True),
            TApp(TConst("suc"), TConst("zero")),
        )

    def test_unfolding_applies_the_stored_spine(self):
        world = nat_world()
        world.add_def("id", VLam("x", Closure((), TVar(0), "x")))
        value = VNeutral(HDef("id"), (VType(0),))
        self.assertEqual(readback(world, value), TApp(TConst("id"), TType(0)))
        self.assertEqual(readback(world, value, 0, unfold=True), TType(0))

    def test_unknown_value_is_internal(self):
        with self.assertRaises(InternalError):
            readback(self.world, "not a value")

    def test_parameterised_constructor_keeps_parameters_first(self):
        world = pair_world()
        value = VCtor(
            "Pair",
            "mk",
            (VData("Nat", ()),),
            (VCtor("Nat", "zero", (), ()),),
        )
        self.assertEqual(
            format_term(readback(world, value)),
            "mk Nat zero",
        )

    def test_parameterised_data_reads_back_its_parameters(self):
        world = pair_world()
        value = VData("Pair", (VData("Nat", ()),))
        self.assertEqual(readback(world, value), TApp(TConst("Pair"), TConst("Nat")))


class RoundTripTests(unittest.TestCase):
    def test_evaluate_then_read_back_is_stable(self):
        env = env_of(NAT_PLUS, BOOL_OPS, EQ)
        texts = [
            "plus (suc (suc zero)) (suc zero)",
            "not (not true)",
            "refl Nat zero",
            "nat_elim (fun _ => Nat) zero (fun k ih => suc ih)",
        ]
        for text in texts:
            with self.subTest(text=text):
                core, _ty = check_term(env, text)
                value = eval_term(env.world, (), core)
                term = readback(env.world, value, 0, unfold=True)
                self.assertIsNotNone(term)

    def test_eta_expansion_is_caught_by_conv(self):
        env = env_of(
            NAT,
            "def f : Nat -> Nat := fun x => x\n"
            "def g : Nat -> Nat := fun x => f x\n",
        )
        a = env.entries["f"].body_value
        b = env.entries["g"].body_value
        self.assertTrue(conv(env.world, a, b))


if __name__ == "__main__":
    unittest.main()
