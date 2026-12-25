"""Tests for the kernel: environments, resolution, typing and declarations."""

import unittest

from pistis.errors import CheckError, InternalError, ParseError
from pistis.kernel import (
    Context,
    DataEntry,
    DefEntry,
    ElimEntry,
    Environment,
    check,
    check_program,
    check_source,
    check_term,
    eliminator_name,
    infer,
    resolve,
    show_value,
    to_surface,
)
from pistis.nbe import (
    HConst,
    conv,
    HVar,
    VCtor,
    VData,
    VNeutral,
    VType,
    readback,
)
from pistis.parser import parse_expression, parse_program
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
from tests.support import (
    BOOL,
    BOOL_OPS,
    EQ,
    LIST,
    LIST_APPEND,
    NAT,
    NAT_ONE,
    NAT_PLUS,
    close,
    declared_type,
    env_of,
    example_text,
    expect_check_error,
    infer_text,
)


def typed(text):
    """Type text of a closed, inferable term in an environment."""
    return infer_text(env_of(NAT, BOOL, LIST, EQ), text)


class EnvironmentTests(unittest.TestCase):
    def test_empty_environment(self):
        env = Environment()
        self.assertEqual(env.entries, {})
        self.assertEqual(env.order, [])
        self.assertFalse(env.has("Nat"))
        self.assertIsNone(env.get("Nat"))

    def test_has_and_get_after_checking(self):
        env = env_of(NAT)
        self.assertTrue(env.has("Nat"))
        self.assertIsInstance(env.get("Nat"), DataEntry)
        self.assertIsInstance(env.get("zero"), type(env.get("zero")))
        self.assertIsNone(env.get("missing"))

    def test_order_records_declarations(self):
        env = env_of(NAT, "def one : Nat := suc zero")
        self.assertEqual(env.order, [("data", "Nat"), ("def", "one")])

    def test_environment_is_reused_incrementally(self):
        env = Environment()
        self.assertIs(check_program(parse_program(NAT), env), env)
        check_source("def one : Nat := suc zero", "<test>", env)
        self.assertTrue(env.has("one"))
        check_source("def two : Nat := suc one", "<test>", env)
        self.assertTrue(env.has("two"))


class ContextTests(unittest.TestCase):
    def test_empty_context(self):
        ctx = Context()
        self.assertEqual(ctx.depth, 0)
        self.assertEqual(ctx.names(), ())
        self.assertEqual(ctx.env(), ())
        self.assertIsNone(ctx.lookup(0))
        self.assertIsNone(ctx.lookup(-1))

    def test_bind_is_newest_first(self):
        ctx = Context().bind("A", VType(0)).bind("x", VType(1))
        self.assertEqual(ctx.depth, 2)
        self.assertEqual(ctx.names(), ("x", "A"))
        self.assertEqual(ctx.lookup(0), VType(1))
        self.assertEqual(ctx.lookup(1), VType(0))
        self.assertIsNone(ctx.lookup(2))

    def test_env_assigns_levels_from_the_outside_in(self):
        ctx = Context().bind("A", VType(0)).bind("x", VType(0))
        self.assertEqual(ctx.env(), (VNeutral(HVar(1), ()), VNeutral(HVar(0), ())))

    def test_context_is_immutable(self):
        ctx = Context()
        other = ctx.bind("x", VType(0))
        self.assertEqual(ctx.depth, 0)
        self.assertEqual(other.depth, 1)
        self.assertEqual(ctx, Context())


class NameTests(unittest.TestCase):
    def test_eliminator_names(self):
        self.assertEqual(eliminator_name("Nat"), "nat_elim")
        self.assertEqual(eliminator_name("List"), "list_elim")
        self.assertEqual(eliminator_name("Void"), "void_elim")
        self.assertEqual(eliminator_name("Prod"), "prod_elim")
        self.assertEqual(eliminator_name("Bool"), "bool_elim")
        self.assertEqual(eliminator_name("AB"), "aB_elim")
        self.assertEqual(eliminator_name("nat"), "nat_elim")
        self.assertEqual(eliminator_name(""), "_elim")


class ResolveTests(unittest.TestCase):
    def setUp(self):
        self.env = env_of(NAT, BOOL)

    def test_global_name(self):
        self.assertEqual(resolve(self.env, SName("Nat")), TConst("Nat"))

    def test_local_name_wins_over_global(self):
        self.assertEqual(resolve(self.env, SName("Nat"), ("Nat",)), TVar(0))

    def test_innermost_binder_wins(self):
        self.assertEqual(resolve(self.env, SName("x"), ("x", "x")), TVar(0))
        self.assertEqual(resolve(self.env, SName("x"), ("x", "y")), TVar(1))

    def test_unknown_name(self):
        with self.assertRaises(CheckError) as caught:
            resolve(self.env, SName("missing"))
        self.assertEqual(caught.exception.message, "unknown name 'missing'")
        self.assertIsNone(caught.exception.where)

    def test_types(self):
        self.assertEqual(resolve(self.env, SType(0)), TType(0))
        self.assertEqual(resolve(self.env, SType(4)), TType(4))

    def test_pi(self):
        core = resolve(self.env, SPi("x", SName("Nat"), SName("x")))
        self.assertEqual(core, TPi("x", TConst("Nat"), TVar(0)))

    def test_pi_codomain_can_refer_to_the_binder_and_globals(self):
        surface = parse_expression("(A : Type 0) -> (x : A) -> A")
        core = resolve(self.env, surface)
        self.assertEqual(
            core,
            TPi("A", TType(0), TPi("x", TVar(0), TVar(1))),
        )

    def test_lambda(self):
        core = resolve(self.env, SLam("x", SName("x")))
        self.assertEqual(core, TLam("x", TVar(0)))

    def test_application(self):
        core = resolve(self.env, SApp(SName("suc"), SName("zero")))
        self.assertEqual(core, TApp(TConst("suc"), TConst("zero")))

    def test_eq_refl_j(self):
        self.assertEqual(
            resolve(self.env, SEq(SName("Nat"), SName("zero"), SName("zero"))),
            TEq(TConst("Nat"), TConst("zero"), TConst("zero")),
        )
        self.assertEqual(
            resolve(self.env, SRefl(SName("Nat"), SName("zero"))),
            TRefl(TConst("Nat"), TConst("zero")),
        )
        surface = parse_expression(
            "J Nat (fun a b _ => Eq Nat a b) (fun a => refl Nat a) zero zero (refl Nat zero)"
        )
        core = resolve(self.env, surface)
        self.assertIsInstance(core, TJ)
        self.assertEqual(core.lhs, TConst("zero"))
        self.assertEqual(core.proof, TRefl(TConst("Nat"), TConst("zero")))

    def test_cannot_resolve_a_non_surface(self):
        with self.assertRaises(InternalError):
            resolve(self.env, TConst("Nat"))


class ToSurfaceTests(unittest.TestCase):
    def setUp(self):
        self.env = env_of(NAT, BOOL)

    def avoid(self):
        return frozenset(self.env.entries)

    def test_round_trip_of_closed_terms(self):
        for text in ["Nat", "Nat -> Nat", "fun x => x", "Eq Nat zero zero"]:
            with self.subTest(text=text):
                surface = parse_expression(text)
                core = resolve(self.env, surface)
                again = resolve(self.env, to_surface(core, avoid=self.avoid()))
                self.assertEqual(core, again)

    def test_bound_variables_use_their_names(self):
        surface = to_surface(TLam("x", TVar(0)), avoid=self.avoid())
        self.assertEqual(surface, SLam("x", SName("x")))

    def test_free_variables_use_the_scope(self):
        surface = to_surface(TPi("y", TConst("Nat"), TVar(1)), scope=("x",))
        self.assertEqual(surface, SPi("y", SName("Nat"), SName("x")))

    def test_unused_underscore_binder_stays_underscore(self):
        surface = to_surface(TLam("_", TConst("Nat")), avoid=self.avoid())
        self.assertEqual(surface, SLam("_", SName("Nat")))

    def test_used_underscore_binder_gets_renamed(self):
        surface = to_surface(TLam("_", TVar(0)), avoid=self.avoid())
        self.assertEqual(surface, SLam("x", SName("x")))

    def test_binder_that_collides_with_a_global_is_renamed(self):
        surface = to_surface(TPi("Nat", TType(0), TVar(0)), avoid=self.avoid())
        self.assertEqual(format_surface(surface), "(Nat1 : Type 0) -> Nat1")

    def test_binder_that_collides_with_the_scope_is_renamed(self):
        surface = to_surface(TPi("x", TType(0), TVar(0)), avoid=self.avoid())
        self.assertEqual(format_surface(surface), "(x : Type 0) -> x")
        surface = to_surface(TPi("x", TType(0), TVar(0)), scope=("x",), avoid=self.avoid())
        self.assertEqual(format_surface(surface), "(x1 : Type 0) -> x1")

    def test_application_eq_refl_j_render(self):
        self.assertIsInstance(to_surface(TApp(TConst("suc"), TConst("zero"))), SApp)
        self.assertIsInstance(to_surface(TEq(TConst("Nat"), TConst("zero"), TConst("zero"))), SEq)
        self.assertIsInstance(to_surface(TRefl(TConst("Nat"), TConst("zero"))), SRefl)
        self.assertIsInstance(
            to_surface(
                TJ(
                    TConst("Nat"),
                    TConst("motive"),
                    TConst("base"),
                    TConst("lhs"),
                    TConst("rhs"),
                    TConst("proof"),
                ),
                avoid=frozenset({"Nat", "motive", "base", "lhs", "rhs", "proof"}),
            ),
            SJ,
        )

    def test_unbound_variable_is_internal(self):
        with self.assertRaises(InternalError) as caught:
            to_surface(TVar(0))
        self.assertIn("unbound variable", caught.exception.message)

    def test_cannot_convert_non_terms(self):
        with self.assertRaises(InternalError):
            to_surface("Nat")


class ShowValueTests(unittest.TestCase):
    def test_values_without_a_context(self):
        env = env_of(NAT)
        self.assertEqual(show_value(env.world, VType(0)), "Type 0")
        self.assertEqual(show_value(env.world, VData("Nat", ())), "Nat")
        self.assertEqual(
            show_value(env.world, VData("List", (VData("Nat", ()),))),
            "List Nat",
        )

    def test_neutral_variables_use_context_names(self):
        env = env_of(NAT)
        ctx = Context().bind("n", VData("Nat", ()))
        self.assertEqual(show_value(env.world, VNeutral(HVar(0), ()), ctx), "n")

    def test_newest_binder_is_index_zero(self):
        env = env_of(NAT)
        ctx = Context().bind("x", VData("Nat", ())).bind("y", VData("Nat", ()))
        self.assertEqual(show_value(env.world, VNeutral(HVar(0), ()), ctx), "x")
        self.assertEqual(show_value(env.world, VNeutral(HVar(1), ()), ctx), "y")

    def test_constant_neutral(self):
        env = env_of(NAT)
        self.assertEqual(show_value(env.world, VNeutral(HConst("zero"), ())), "zero")

    def test_constructor_value(self):
        env = env_of(NAT)
        value = VCtor("Nat", "suc", (), (VCtor("Nat", "zero", (), ()),))
        self.assertEqual(show_value(env.world, value), "suc zero")


class InferTests(unittest.TestCase):
    def setUp(self):
        self.env = env_of(NAT, BOOL, LIST, EQ)

    def test_variable_uses_the_context(self):
        ctx = Context().bind("n", VData("Nat", ()))
        self.assertEqual(infer(self.env, ctx, TVar(0)), VData("Nat", ()))

    def test_variable_out_of_scope_is_internal(self):
        with self.assertRaises(InternalError) as caught:
            infer(self.env, Context(), TVar(0))
        self.assertIn("not in scope", caught.exception.message)

    def test_unknown_constant_is_internal(self):
        with self.assertRaises(InternalError) as caught:
            infer(self.env, Context(), TConst("ghost"))
        self.assertIn("unknown constant", caught.exception.message)

    def test_universes(self):
        self.assertEqual(check_term(self.env, "Type 0")[1], VType(1))
        self.assertEqual(check_term(self.env, "Type 3")[1], VType(4))

    def test_type_of_data_type(self):
        self.assertEqual(self.env.entries["Nat"].type_value, VType(0))
        self.assertEqual(typed("Nat"), "Type 0")

    def test_pi_lives_one_level_above_its_parts(self):
        self.assertEqual(typed("Nat -> Nat"), "Type 0")
        self.assertEqual(typed("(x : Nat) -> Eq Nat x x"), "Type 0")
        self.assertEqual(typed("(A : Type 0) -> A -> A"), "Type 1")
        self.assertEqual(typed("(A : Type 1) -> A"), "Type 2")
        self.assertEqual(typed("((A : Type 0) -> A) -> Nat"), "Type 1")

    def test_pi_domain_must_be_a_type(self):
        expect_check_error(
            NAT + "def bad : Type 0 := (x : zero) -> Nat",
            "the domain of a function type must be a type, but it has type Nat",
            where="definition 'bad'",
        )

    def test_pi_codomain_must_be_a_type(self):
        expect_check_error(
            NAT + "def bad : Type 0 := (x : Nat) -> zero",
            "the codomain of a function type must be a type, but it has type Nat",
            where="definition 'bad'",
        )

    def test_lambda_cannot_be_inferred(self):
        with self.assertRaises(CheckError) as caught:
            check_term(self.env, "fun x => x")
        self.assertEqual(
            caught.exception.message,
            "cannot infer the type of an unannotated function",
        )

    def test_application_requires_a_function(self):
        with self.assertRaises(CheckError) as caught:
            check_term(self.env, "zero zero")
        self.assertEqual(
            caught.exception.message,
            "cannot apply a term of type Nat, because it is not a function type",
        )

    def test_application_checks_its_argument(self):
        with self.assertRaises(CheckError) as caught:
            check_term(self.env, "suc true")
        self.assertEqual(
            caught.exception.message,
            "the argument has type Bool, which is not Nat",
        )

    def test_application_instantiates_the_codomain(self):
        core, ty = check_term(self.env, "cons Nat zero")
        self.assertEqual(format_term(readback(self.env.world, ty, 0)), "List Nat -> List Nat")

    def test_dependent_application_result_type(self):
        core, ty = check_term(self.env, "cons Nat zero")
        result_ty = infer(self.env, Context().bind("xs", VData("List", (VData("Nat", ()),))), TApp(core, TVar(0)))
        self.assertEqual(format_term(readback(self.env.world, result_ty, 0)), "List Nat")

    def test_eq_typing(self):
        self.assertEqual(typed("Eq Nat zero zero"), "Type 0")
        self.assertEqual(typed("Eq (Type 0) Nat Nat"), "Type 1")
        self.assertEqual(typed("Eq (List Nat) (nil Nat) (nil Nat)"), "Type 0")

    def test_eq_requires_a_type(self):
        with self.assertRaises(CheckError) as caught:
            check_term(self.env, "Eq zero zero zero")
        self.assertEqual(
            caught.exception.message,
            "the first argument of Eq must be a type, but it has type Nat",
        )

    def test_eq_checks_both_sides(self):
        with self.assertRaises(CheckError) as caught:
            check_term(self.env, "Eq Nat true zero")
        self.assertEqual(
            caught.exception.message,
            "the left side of Eq has type Bool, which is not Nat",
        )
        with self.assertRaises(CheckError) as caught:
            check_term(self.env, "Eq Nat zero true")
        self.assertEqual(
            caught.exception.message,
            "the right side of Eq has type Bool, which is not Nat",
        )

    def test_refl_typing(self):
        core, ty = check_term(self.env, "refl Nat zero")
        self.assertEqual(core, TRefl(TConst("Nat"), TConst("zero")))
        self.assertEqual(
            format_term(readback(self.env.world, ty, 0)),
            "Eq Nat zero zero",
        )

    def test_refl_requires_a_type(self):
        with self.assertRaises(CheckError) as caught:
            check_term(self.env, "refl zero zero")
        self.assertEqual(
            caught.exception.message,
            "the first argument of refl must be a type, but it has type Nat",
        )

    def test_refl_checks_its_term(self):
        with self.assertRaises(CheckError) as caught:
            check_term(self.env, "refl Nat true")
        self.assertEqual(
            caught.exception.message,
            "the term argument of refl has type Bool, which is not Nat",
        )


class JTypingTests(unittest.TestCase):
    def setUp(self):
        self.env = env_of(NAT, BOOL, EQ)

    def test_identity_elimination(self):
        core, ty = check_term(
            self.env,
            "J Nat (fun a b _ => Eq Nat a b) (fun a => refl Nat a) zero zero (refl Nat zero)",
        )
        self.assertEqual(format_term(readback(self.env.world, ty, 0)), "Eq Nat zero zero")

    def test_nondependent_elimination(self):
        core, ty = check_term(
            self.env,
            "J Nat (fun a b _ => Nat) (fun a => zero) zero zero (refl Nat zero)",
        )
        self.assertEqual(format_term(readback(self.env.world, ty, 0)), "Nat")

    def test_dependent_motive_can_use_both_endpoints(self):
        core, ty = check_term(
            self.env,
            "J Nat (fun a b _ => Eq Nat a b) (fun a => refl Nat a) zero zero (refl Nat zero)",
        )
        self.assertEqual(format_term(readback(self.env.world, ty, 0)), "Eq Nat zero zero")

    def test_first_argument_must_be_a_type(self):
        with self.assertRaises(CheckError) as caught:
            check_term(
                self.env,
                "J zero (fun a b _ => Nat) (fun a => zero) zero zero (refl Nat zero)",
            )
        self.assertEqual(
            caught.exception.message,
            "the first argument of J must be a type, but it has type Nat",
        )

    def test_motive_must_have_the_expected_type(self):
        with self.assertRaises(CheckError) as caught:
            check_term(self.env, "J Nat zero (fun a => zero) zero zero (refl Nat zero)")
        self.assertEqual(
            caught.exception.message,
            "the motive of J has type Nat, which is not (x : Nat) -> (y : Nat) -> Eq Nat x y -> Type 0",
        )

    def test_motive_body_must_live_in_type_zero(self):
        with self.assertRaises(CheckError) as caught:
            check_term(
                self.env,
                "J Nat (fun a b _ => Type 0) (fun a => zero) zero zero (refl Nat zero)",
            )
        self.assertIn("the body of the function has type Type 1, which is not Type 0", caught.exception.message)

    def test_base_case_must_be_a_function(self):
        with self.assertRaises(CheckError) as caught:
            check_term(
                self.env,
                "J Nat (fun a b _ => Nat) zero zero zero (refl Nat zero)",
            )
        self.assertEqual(
            caught.exception.message,
            "the base case of J has type Nat, which is not Nat -> Nat",
        )

    def test_base_case_result_is_checked(self):
        with self.assertRaises(CheckError) as caught:
            check_term(
                self.env,
                "J Nat (fun a b _ => Nat) (fun a => true) zero zero (refl Nat zero)",
            )
        self.assertIn("the body of the function has type Bool, which is not Nat", caught.exception.message)

    def test_endpoints_must_have_type_a(self):
        with self.assertRaises(CheckError) as caught:
            check_term(
                self.env,
                "J Nat (fun a b _ => Nat) (fun a => zero) true zero (refl Nat zero)",
            )
        self.assertEqual(
            caught.exception.message,
            "the left index of J has type Bool, which is not Nat",
        )
        with self.assertRaises(CheckError) as caught:
            check_term(
                self.env,
                "J Nat (fun a b _ => Nat) (fun a => zero) zero true (refl Nat zero)",
            )
        self.assertEqual(
            caught.exception.message,
            "the right index of J has type Bool, which is not Nat",
        )

    def test_proof_must_have_the_right_endpoints(self):
        with self.assertRaises(CheckError) as caught:
            check_term(
                self.env,
                "J Nat (fun a b _ => Nat) (fun a => zero) zero (suc zero) (refl Nat zero)",
            )
        self.assertEqual(
            caught.exception.message,
            "the proof argument of J has type Eq Nat zero zero, which is not Eq Nat zero (suc zero)",
        )
        with self.assertRaises(CheckError) as caught:
            check_term(
                self.env,
                "J Nat (fun a b _ => Nat) (fun a => zero) zero zero zero",
            )
        self.assertEqual(
            caught.exception.message,
            "the proof argument of J has type Nat, which is not Eq Nat zero zero",
        )


class CheckTests(unittest.TestCase):
    def setUp(self):
        self.env = env_of(NAT, BOOL)

    def test_lambda_against_pi(self):
        # The surface language has untyped lambda binders, so a lambda is
        # checked against an expected function type rather than inferred.
        env = env_of(NAT, "def id : Nat -> Nat := fun x => x")
        self.assertIsInstance(env.entries["id"], DefEntry)
        self.assertEqual(close(env, "id zero"), "zero")

    def test_lambda_against_non_function(self):
        error = expect_check_error(
            NAT + "def bad : Nat := fun x => x",
            "the body of definition 'bad' is a function, but the expected type Nat is not a function type",
            where="definition 'bad'",
        )

    def test_lambda_body_is_checked(self):
        expect_check_error(
            NAT + BOOL + "def bad : Nat -> Nat := fun x => true",
            "the body of the function has type Bool, which is not Nat",
            where="definition 'bad'",
        )

    def test_check_accepts_convertible_terms(self):
        env = env_of(NAT, "def f : Nat -> Nat := fun x => x")
        core = resolve(env, parse_expression("f zero"))
        check(env, Context(), core, VData("Nat", ()))

    def test_check_reports_mismatch_with_both_types(self):
        with self.assertRaises(CheckError) as caught:
            check(
                self.env,
                Context(),
                TConst("true"),
                VData("Nat", ()),
                "the subject",
            )
        self.assertEqual(
            caught.exception.message,
            "the subject has type Bool, which is not Nat",
        )

    def test_check_error_uses_the_context_names(self):
        ctx = Context().bind("n", VData("Nat", ()))
        with self.assertRaises(CheckError) as caught:
            check(self.env, ctx, TVar(0), VData("Bool", ()), "the body")
        self.assertEqual(
            caught.exception.message,
            "the body has type Nat, which is not Bool",
        )


class DataDeclarationTests(unittest.TestCase):
    def test_empty_data_type(self):
        env = env_of("data Void : Type 0 where")
        self.assertEqual(
            declared_type(env, "void_elim"),
            "(P : Void -> Type 0) -> (target : Void) -> P target",
        )
        self.assertEqual(declared_type(env, "Void"), "Type 0")
        self.assertEqual(env.entries["Void"].param_names, ())
        self.assertEqual(env.entries["Void"].ctor_names, ())
        self.assertEqual(env.entries["Void"].elim_name, "void_elim")
        self.assertEqual(env.order, [("data", "Void")])

    def test_nat_signatures(self):
        env = env_of(NAT)
        self.assertEqual(declared_type(env, "zero"), "Nat")
        self.assertEqual(declared_type(env, "suc"), "Nat -> Nat")
        self.assertEqual(
            declared_type(env, "nat_elim"),
            "(P : Nat -> Type 0) -> P zero -> ((n : Nat) -> P n -> P (suc n)) -> (target : Nat) -> P target",
        )

    def test_nat_recursion_flags(self):
        env = env_of(NAT)
        self.assertEqual(env.entries["zero"].flags, ())
        self.assertEqual(env.entries["zero"].nargs, 0)
        self.assertEqual(env.entries["suc"].flags, (True,))
        self.assertEqual(env.entries["suc"].nargs, 1)
        self.assertEqual(env.entries["suc"].data, "Nat")
        self.assertEqual(env.entries["suc"].nparams, 0)

    def test_entries_have_expected_classes(self):
        env = env_of(NAT, "def one : Nat := suc zero")
        self.assertIsInstance(env.entries["Nat"], DataEntry)
        self.assertIsInstance(env.entries["nat_elim"], ElimEntry)
        self.assertEqual(env.entries["nat_elim"].data, "Nat")
        self.assertEqual(env.entries["nat_elim"].ctor_names, ("zero", "suc"))
        self.assertIsInstance(env.entries["one"], DefEntry)

    def test_data_with_parameters(self):
        env = env_of(LIST)
        entry = env.entries["List"]
        self.assertEqual(entry.param_names, ("A",))
        self.assertEqual(entry.param_type_cores, (TType(0),))
        self.assertEqual(entry.type_core, TPi("A", TType(0), TType(0)))
        self.assertEqual(declared_type(env, "nil"), "(A : Type 0) -> List A")
        self.assertEqual(
            declared_type(env, "cons"),
            "(A : Type 0) -> A -> List A -> List A",
        )
        self.assertEqual(
            declared_type(env, "list_elim"),
            "(A : Type 0) -> (P : List A -> Type 0) -> P (nil A) -> "
            "((a : A) -> (xs : List A) -> P xs -> P (cons A a xs)) -> "
            "(target : List A) -> P target",
        )
        self.assertEqual(env.entries["cons"].flags, (False, True))

    def test_parameterised_eliminator_has_parameter_and_motive(self):
        env = env_of(LIST)
        entry = env.entries["list_elim"]
        self.assertEqual(entry.nparams, 1)
        self.assertEqual(entry.ctor_names, ("nil", "cons"))

    def test_dependent_parameter_type(self):
        source = (
            NAT
            + "data Some (F : Nat -> Type 0) : Type 0 where\n"
            "  | pack : (n : Nat) -> (x : F n) -> Some F\n"
        )
        env = env_of(source)
        self.assertEqual(
            declared_type(env, "pack"),
            "(F : Nat -> Type 0) -> (n : Nat) -> F n -> Some F",
        )
        self.assertEqual(
            declared_type(env, "some_elim"),
            "(F : Nat -> Type 0) -> (P : Some F -> Type 0) -> "
            "((n : Nat) -> (x : F n) -> P (pack F n x)) -> "
            "(target : Some F) -> P target",
        )
        self.assertEqual(env.entries["pack"].flags, (False, False))
        self.assertEqual(
            env.entries["Some"].type_core,
            TPi("F", TPi("_", TConst("Nat"), TType(0)), TType(0)),
        )

    def test_two_parameters_with_dependent_result(self):
        env = env_of(
            "data Prod (A : Type 0) (B : Type 0) : Type 0 where\n"
            "  | pair : (a : A) -> (b : B) -> Prod A B\n"
        )
        self.assertEqual(
            declared_type(env, "prod_elim"),
            "(A : Type 0) -> (B : Type 0) -> (P : Prod A B -> Type 0) -> "
            "((a : A) -> (b : B) -> P (pair A B a b)) -> "
            "(target : Prod A B) -> P target",
        )

    def test_eliminator_renames_parameters_that_shadow_globals(self):
        env = env_of(
            NAT,
            "def fst : Nat := zero\n"
            "data Pair (fst : Type 0) (snd : Type 0) : Type 0 where\n"
            "  | pair : (a : fst) -> (b : snd) -> Pair fst snd\n",
        )
        self.assertEqual(
            declared_type(env, "pair_elim"),
            "(fst1 : Type 0) -> (snd : Type 0) -> (P : Pair fst1 snd -> Type 0) -> "
            "((a : fst1) -> (b : snd) -> P (pair fst1 snd a b)) -> "
            "(target : Pair fst1 snd) -> P target",
        )

    def test_multiple_recursive_arguments_get_induction_hypotheses(self):
        env = env_of(
            "data Tree : Type 0 where\n"
            "  | leaf : Tree\n"
            "  | node : (l : Tree) -> (r : Tree) -> Tree\n"
        )
        self.assertEqual(
            declared_type(env, "tree_elim"),
            "(P : Tree -> Type 0) -> P leaf -> "
            "((l : Tree) -> P l -> (r : Tree) -> P r -> P (node l r)) -> "
            "(target : Tree) -> P target",
        )
        self.assertEqual(env.entries["node"].flags, (True, True))

    def test_higher_order_nonrecursive_argument_is_allowed(self):
        env = env_of(
            NAT
            + "data Fun : Type 0 where\n"
            "  | lam : (f : Nat -> Nat) -> Fun\n"
        )
        self.assertEqual(declared_type(env, "lam"), "(Nat -> Nat) -> Fun")
        self.assertEqual(env.entries["lam"].flags, (False,))
        self.assertEqual(
            declared_type(env, "fun_elim"),
            "(P : Fun -> Type 0) -> ((f : Nat -> Nat) -> P (lam f)) -> (target : Fun) -> P target",
        )

    def test_recursive_argument_can_be_mixed_with_ordinary_ones(self):
        env = env_of(
            NAT
            + BOOL
            + "data Rose : Type 0 where\n"
            "  | rose : (n : Nat) -> (r : Rose) -> (b : Bool) -> Rose\n"
        )
        self.assertEqual(env.entries["rose"].flags, (False, True, False))
        self.assertEqual(
            declared_type(env, "rose_elim"),
            "(P : Rose -> Type 0) -> "
            "((n : Nat) -> (r : Rose) -> P r -> (b : Bool) -> P (rose n r b)) -> "
            "(target : Rose) -> P target",
        )

    def test_data_type_must_live_in_type_zero(self):
        expect_check_error(
            "data Bad : Type 1 where",
            "data type 'Bad' must live in Type 0, not Type 1",
            where="data 'Bad'",
        )

    def test_duplicate_data_name(self):
        expect_check_error(NAT + NAT, "the name 'Nat' is already declared", where="data 'Nat'")

    def test_duplicate_parameter(self):
        expect_check_error(
            "data T (x : Type 0) (x : Type 0) : Type 0 where",
            "the parameter 'x' is used twice in the header of data type 'T'",
            where="data 'T'",
        )

    def test_parameter_with_the_data_name(self):
        expect_check_error(
            "data T (T : Type 0) : Type 0 where",
            "the parameter 'T' has the same name as data type 'T'",
            where="data 'T'",
        )

    def test_parameter_type_must_be_a_type(self):
        expect_check_error(
            NAT + "data T (x : zero) : Type 0 where",
            "the type of parameter 'x' of data type 'T' must be a type, but it has type Nat",
            where="data 'T'",
        )

    def test_parameter_type_can_be_a_function_into_type_zero(self):
        env = env_of(NAT, "data Some (F : Nat -> Type 0) : Type 0 where | pack : Some F")
        self.assertEqual(env.entries["Some"].param_names, ("F",))

    def test_eliminator_name_collision(self):
        expect_check_error(
            "data Unit : Type 0 where | unit : Unit\n"
            "def nat_elim : Unit := unit\n"
            "data Nat : Type 0 where | zero : Nat",
            "the name 'nat_elim', needed for the eliminator of data type 'Nat', is already declared",
            where="data 'Nat'",
        )

    def test_constructor_name_collision_with_a_global(self):
        expect_check_error(
            "data Unit : Type 0 where | unit : Unit\n"
            "data T : Type 0 where | unit : T",
            "the constructor 'unit' of data type 'T' has a name that is already in use",
            where="data 'T'",
        )

    def test_duplicate_constructor_names(self):
        expect_check_error(
            "data T : Type 0 where | c : T | c : T",
            "the constructor 'c' of data type 'T' has a name that is already in use",
            where="data 'T'",
        )

    def test_constructor_cannot_share_a_parameter_name(self):
        expect_check_error(
            "data T (A : Type 0) : Type 0 where | A : T A",
            "the constructor 'A' of data type 'T' has the same name as a parameter",
            where="data 'T'",
        )

    def test_constructor_type_must_be_a_type(self):
        expect_check_error(
            NAT + "data T : Type 0 where | c : zero",
            "the type of constructor 'c' of data type 'T' must be a type, but it has type Nat",
            where="data 'T'",
        )

    def test_constructor_must_return_its_data_type(self):
        expect_check_error(
            NAT + "data T : Type 0 where | c : Nat",
            "the type of constructor 'c' must end in 'T', but it ends in Nat",
            where="data 'T'",
        )

    def test_constructor_must_return_its_parameters(self):
        expect_check_error(
            NAT
            + "data Box (A : Type 0) : Type 0 where | mk : Box Nat",
            "the type of constructor 'mk' must end in 'Box A', but it ends in Box Nat",
            where="data 'Box'",
        )

    def test_constructor_argument_types_must_be_types(self):
        expect_check_error(
            NAT + "data T : Type 0 where | c : (x : zero) -> T",
            "the domain of a function type must be a type, but it has type Nat",
            where="data 'T'",
        )

    def test_constructor_argument_type_must_live_in_type_zero(self):
        error = expect_check_error(
            "data U : Type 0 where | u : (A : Type 0) -> U",
            "the type of argument 'A' of constructor 'u' lives in Type 1, "
            "but every constructor argument must be a type in Type 0",
            where="data 'U'",
        )

    def test_direct_negative_occurrence_is_rejected(self):
        expect_check_error(
            "data Bad : Type 0 where | mk : (Bad -> Bad) -> Bad",
            "data type 'Bad' occurs in the type of argument 1 of constructor 'mk' "
            "in a position we do not support; only direct recursive arguments "
            "of type 'Bad ...' are allowed",
            where="data 'Bad'",
        )

    def test_nested_negative_occurrence_is_rejected(self):
        expect_check_error(
            "data Box (A : Type 0) : Type 0 where | mk : (x : A) -> Box A\n"
            "data Bad : Type 0 where | bad : (b : Box Bad) -> Bad",
            "data type 'Bad' occurs in the type of argument 'b' of constructor 'bad'",
            where="data 'Bad'",
        )

    def test_negative_occurrence_through_a_definition_is_rejected(self):
        expect_check_error(
            NAT
            + "def Id : Type 0 -> Type 0 := fun X => X\n"
            "data Bad : Type 0 where | mk : (x : Id (Bad -> Bad)) -> Bad",
            "data type 'Bad' occurs in the type of argument 'x' of constructor 'mk'",
            where="data 'Bad'",
        )

    def test_negative_occurrence_in_a_definition_type_of_a_constructor_argument(self):
        expect_check_error(
            NAT
            + "def Lower : Type 0 -> Type 0 := fun X => X\n"
            "data Bad : Type 0 where | mk : (f : Lower Bad -> Nat) -> Bad",
            "data type 'Bad' occurs in the type of argument 'f' of constructor 'mk'",
            where="data 'Bad'",
        )

    def test_recursive_argument_must_use_the_parameters_exactly(self):
        expect_check_error(
            "data D (A : Type 0) (B : Type 0) : Type 0 where\n"
            "  | mk : (x : D B A) -> D A B",
            "recursive argument 'x' of constructor 'mk' must be 'D' applied to the data parameters exactly",
            where="data 'D'",
        )

    def test_indexed_result_is_rejected(self):
        # Data types are parameterised, not indexed: every constructor result
        # must use the parameters exactly as they appear in the header.
        expect_check_error(
            NAT
            + "data Vec (A : Type 0) (n : Nat) : Type 0 where\n"
            "  | vnil : Vec A zero\n"
            "  | vcons : (a : A) -> (m : Nat) -> (v : Vec A m) -> Vec A (suc m)",
            "the type of constructor 'vnil' must end in 'Vec A n', but it ends in Vec A zero",
            where="data 'Vec'",
        )

    def test_recursive_argument_with_a_different_parameter_is_rejected(self):
        expect_check_error(
            NAT
            + LIST
            + "data D (A : Type 0) : Type 0 where\n"
            "  | mk : (x : D (List A)) -> D A",
            "recursive argument 'x' of constructor 'mk' must be 'D' applied to the data parameters exactly",
            where="data 'D'",
        )

    def test_failed_data_declaration_leaves_no_partial_state(self):
        env = env_of(NAT)
        before = dict(env.entries)
        before_datas = dict(env.world.datas)
        before_ctors = dict(env.world.ctors)
        before_elims = dict(env.world.elims)
        with self.assertRaises(CheckError):
            check_source(
                "data Bad : Type 0 where\n"
                "  | good : Bad\n"
                "  | bad : (Bad -> Bad) -> Bad\n",
                "<test>",
                env,
            )
        self.assertEqual(env.entries, before)
        self.assertEqual(env.world.datas, before_datas)
        self.assertEqual(env.world.ctors, before_ctors)
        self.assertEqual(env.world.elims, before_elims)
        self.assertEqual(env.order, [("data", "Nat")])
        # The environment still works afterwards.
        check_source("data Unit : Type 0 where | unit : Unit", "<test>", env)
        self.assertTrue(env.has("unit"))


class DefinitionTests(unittest.TestCase):
    def test_basic_definition(self):
        env = env_of(NAT, "def one : Nat := suc zero")
        entry = env.entries["one"]
        self.assertIsInstance(entry, DefEntry)
        self.assertEqual(entry.type_core, TConst("Nat"))
        self.assertEqual(entry.body_core, TApp(TConst("suc"), TConst("zero")))
        self.assertEqual(entry.type_value, VData("Nat", ()))
        self.assertEqual(entry.body_value, VCtor("Nat", "suc", (), (VCtor("Nat", "zero", (), ()),)))
        self.assertIn("one", env.world.def_values)
        self.assertEqual(env.order, [("data", "Nat"), ("def", "one")])

    def test_definition_with_binders_becomes_pi_and_lambda(self):
        env = env_of(NAT, "def id (A : Type 0) (x : A) : A := x")
        entry = env.entries["id"]
        self.assertEqual(
            entry.type_core,
            TPi("A", TType(0), TPi("x", TVar(0), TVar(1))),
        )
        self.assertEqual(entry.body_core, TLam("A", TLam("x", TVar(0))))
        self.assertEqual(format_term(entry.type_core), "(A : Type 0) -> A -> A")

    def test_definition_can_be_used_by_later_definitions(self):
        env = env_of(NAT, "def one : Nat := suc zero", "def two : Nat := suc one")
        self.assertEqual(close(env, "two"), "suc (suc zero)")

    def test_definition_unfolds_during_conversion(self):
        env = env_of(NAT_PLUS, "def two : Nat := suc (suc zero)")
        self.assertEqual(close(env, "plus two two"), "suc (suc (suc (suc zero)))")

    def test_definition_is_transparent_in_types(self):
        env = env_of(
            NAT,
            "def Ty : Type 0 := Nat",
            "def x : Ty := zero",
        )
        self.assertEqual(env.entries["x"].type_core, TConst("Ty"))
        self.assertEqual(env.entries["x"].body_core, TConst("zero"))
        self.assertEqual(format_term(env.entries["x"].type_core), "Ty")

    def test_definition_body_can_return_a_type(self):
        env = env_of(NAT, "def MyNat : Type 0 := Nat", "def zero2 : MyNat := zero")
        self.assertTrue(conv(env.world, env.entries["zero2"].type_value, VData("Nat", ())))

    def test_recursive_definition_is_not_in_scope(self):
        expect_check_error(
            NAT + "def loop : Nat := loop",
            "unknown name 'loop'",
            where="definition 'loop'",
        )

    def test_forward_reference_is_not_in_scope(self):
        expect_check_error(
            NAT + "def a : Nat := b\ndef b : Nat := zero",
            "unknown name 'b'",
            where="definition 'a'",
        )

    def test_definition_type_must_be_a_type(self):
        expect_check_error(
            NAT + "def bad : zero := zero",
            "the type of definition 'bad' must be a type, but it has type Nat",
            where="definition 'bad'",
        )

    def test_definition_body_must_match_its_type(self):
        expect_check_error(
            NAT + "def bad : Nat := Type 0",
            "the body of definition 'bad' has type Type 1, which is not Nat",
            where="definition 'bad'",
        )

    def test_equality_body_mismatch_reports_both_equalities(self):
        expect_check_error(
            NAT + "def bad : Eq Nat zero (suc zero) := refl Nat zero",
            "the body of definition 'bad' has type Eq Nat zero zero, "
            "which is not Eq Nat zero (suc zero)",
            where="definition 'bad'",
        )

    def test_duplicate_definition_name(self):
        expect_check_error(
            NAT + "def x : Nat := zero\ndef x : Nat := zero",
            "the name 'x' is already declared",
            where="definition 'x'",
        )

    def test_definition_cannot_shadow_a_data_type(self):
        expect_check_error(
            NAT + "def Nat : Nat := zero",
            "the name 'Nat' is already declared",
            where="definition 'Nat'",
        )

    def test_definition_body_lambda_against_non_function(self):
        expect_check_error(
            NAT + "def bad : Nat := fun x => x",
            "the body of definition 'bad' is a function, but the expected type Nat is not a function type",
            where="definition 'bad'",
        )

    def test_definition_can_abstract_an_equality_proof(self):
        env = env_of(EQ)
        self.assertEqual(
            declared_type(env, "eq_sym"),
            "(A : Type 0) -> (x : A) -> (y : A) -> Eq A x y -> Eq A y x",
        )
        self.assertEqual(
            declared_type(env, "eq_trans"),
            "(A : Type 0) -> (x : A) -> (y : A) -> (z : A) -> Eq A x y -> Eq A y z -> Eq A x z",
        )


class CheckTermTests(unittest.TestCase):
    def setUp(self):
        self.env = env_of(NAT_PLUS)

    def test_returns_core_term_and_type(self):
        core, ty = check_term(self.env, "suc zero")
        self.assertEqual(core, TApp(TConst("suc"), TConst("zero")))
        self.assertEqual(format_term(readback(self.env.world, ty, 0)), "Nat")

    def test_unknown_name(self):
        with self.assertRaises(CheckError) as caught:
            check_term(self.env, "nope")
        self.assertEqual(caught.exception.message, "unknown name 'nope'")

    def test_parse_error_uses_the_given_source(self):
        with self.assertRaises(ParseError) as caught:
            check_term(self.env, "suc (", source="myterm")
        self.assertIn("myterm:", str(caught.exception))

    def test_source_default(self):
        with self.assertRaises(ParseError) as caught:
            check_term(self.env, "suc (")
        self.assertTrue(str(caught.exception).startswith("<term>:"))

    def test_open_term_is_rejected(self):
        with self.assertRaises(CheckError) as caught:
            check_term(self.env, "x")
        self.assertIn("unknown name 'x'", caught.exception.message)


class ExampleFileTests(unittest.TestCase):
    def check_example(self, name, declarations, symbols):
        from pistis.report import check_summary

        text = example_text(name)
        env = check_source(text, "examples/" + name)
        self.assertEqual(
            check_summary(env, "examples/" + name),
            "examples/%s: %d declarations checked (%d symbols)"
            % (name, declarations, symbols),
        )
        return env

    def test_nat_example(self):
        env = self.check_example("nat.pst", 9, 12)
        self.assertEqual(
            declared_type(env, "plus_comm"),
            "(n : Nat) -> (m : Nat) -> Eq Nat (plus n m) (plus m n)",
        )
        self.assertEqual(
            declared_type(env, "plus_assoc"),
            "(a : Nat) -> (b : Nat) -> (c : Nat) -> "
            "Eq Nat (plus (plus a b) c) (plus a (plus b c))",
        )
        self.assertEqual(
            declared_type(env, "cong_suc"),
            "(x : Nat) -> (y : Nat) -> Eq Nat x y -> Eq Nat (suc x) (suc y)",
        )
        self.assertEqual(
            declared_type(env, "plus_zero"),
            "(n : Nat) -> Eq Nat (plus n zero) n",
        )
        self.assertEqual(
            declared_type(env, "plus_suc"),
            "(n : Nat) -> (m : Nat) -> Eq Nat (plus n (suc m)) (suc (plus n m))",
        )

    def test_bool_example(self):
        env = self.check_example("bool.pst", 5, 8)
        self.assertEqual(
            declared_type(env, "not_not"),
            "(b : Bool) -> Eq Bool (not (not b)) b",
        )
        self.assertEqual(
            declared_type(env, "and_comm"),
            "(a : Bool) -> (b : Bool) -> Eq Bool (and a b) (and b a)",
        )
        self.assertEqual(declared_type(env, "not"), "Bool -> Bool")

    def test_list_example(self):
        env = self.check_example("list.pst", 5, 8)
        self.assertEqual(
            declared_type(env, "append"),
            "(A : Type 0) -> List A -> List A -> List A",
        )
        self.assertEqual(
            declared_type(env, "append_nil"),
            "(A : Type 0) -> (xs : List A) -> Eq (List A) (append A xs (nil A)) xs",
        )
        self.assertEqual(
            declared_type(env, "append_assoc"),
            "(A : Type 0) -> (xs : List A) -> (ys : List A) -> (zs : List A) -> "
            "Eq (List A) (append A (append A xs ys) zs) (append A xs (append A ys zs))",
        )
        self.assertEqual(
            declared_type(env, "cong_cons"),
            "(A : Type 0) -> (a : A) -> (xs : List A) -> (ys : List A) -> "
            "Eq (List A) xs ys -> Eq (List A) (cons A a xs) (cons A a ys)",
        )

    def test_logic_example(self):
        env = self.check_example("logic.pst", 8, 11)
        self.assertEqual(declared_type(env, "absurd"), "(A : Type 0) -> Void -> A")
        self.assertEqual(declared_type(env, "not"), "Type 0 -> Type 0")
        self.assertEqual(
            declared_type(env, "contrapositive"),
            "(A : Type 0) -> (B : Type 0) -> (A -> B) -> (B -> Void) -> A -> Void",
        )
        self.assertEqual(
            declared_type(env, "pair_fst_snd"),
            "(A : Type 0) -> (B : Type 0) -> (p : Prod A B) -> "
            "Eq (Prod A B) (pair A B (fst A B p) (snd A B p)) p",
        )

    def test_bad_mismatch_example(self):
        text = example_text("bad/mismatch.pst")
        with self.assertRaises(CheckError) as caught:
            check_source(text, "examples/bad/mismatch.pst")
        self.assertEqual(caught.exception.where, "definition 'bad'")
        self.assertEqual(
            caught.exception.message,
            "the body of definition 'bad' has type Eq Nat zero zero, "
            "which is not Eq Nat zero (suc zero)",
        )

    def test_bad_negative_example(self):
        text = example_text("bad/negative.pst")
        with self.assertRaises(CheckError) as caught:
            check_source(text, "examples/bad/negative.pst")
        self.assertEqual(caught.exception.where, "data 'Bad'")
        self.assertIn("only direct recursive arguments", caught.exception.message)
        self.assertIn("argument 1 of constructor 'mk'", caught.exception.message)

    def test_bad_syntax_example(self):
        text = example_text("bad/syntax.pst")
        with self.assertRaises(ParseError) as caught:
            check_source(text, "examples/bad/syntax.pst")
        error = caught.exception
        self.assertEqual((error.line, error.column), (4, 11))
        self.assertEqual(error.source, "examples/bad/syntax.pst")
        self.assertIn("expected an expression", error.message)

    def test_examples_do_not_share_state(self):
        first = check_source(example_text("nat.pst"), "examples/nat.pst")
        second = check_source(example_text("nat.pst"), "examples/nat.pst")
        self.assertIsNot(first.world, second.world)
        self.assertEqual(len(first.entries), len(second.entries))

    def test_evaluating_example_theorems_terminates(self):
        env = check_source(example_text("nat.pst"), "examples/nat.pst")
        term = "plus (suc (suc zero)) (suc (suc zero))"
        self.assertEqual(close(env, term), "suc (suc (suc (suc zero)))")



if __name__ == "__main__":
    unittest.main()
