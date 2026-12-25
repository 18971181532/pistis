"""Shared programs and helpers for the pistis test suite."""

import contextlib
import io
import os
import sys

from pistis import cli
from pistis.errors import CheckError, ParseError
from pistis.kernel import Context, check_source, check_term, infer, resolve
from pistis.nbe import eval_term, readback
from pistis.parser import parse_expression, parse_program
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

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXAMPLES = os.path.join(ROOT, "examples")


def example_path(*parts):
    return os.path.join(EXAMPLES, *parts)


def example_text(name):
    with open(example_path(name), "r", encoding="utf-8") as handle:
        return handle.read()


NAT = """\
data Nat : Type 0 where
  | zero : Nat
  | suc : (n : Nat) -> Nat
"""

NAT_PLUS = NAT + """\
def plus : Nat -> Nat -> Nat :=
  fun n m => nat_elim (fun _ => Nat) m (fun k ih => suc ih) n
"""

NAT_ONE = NAT + """\
def one : Nat := suc zero
"""

BOOL = """\
data Bool : Type 0 where
  | false : Bool
  | true : Bool
"""

BOOL_OPS = BOOL + """\
def not : Bool -> Bool :=
  fun b => bool_elim (fun _ => Bool) true false b

def and : Bool -> Bool -> Bool :=
  fun a b => bool_elim (fun _ => Bool) false b a

def or : Bool -> Bool -> Bool :=
  fun a b => bool_elim (fun _ => Bool) b true a
"""

LIST = """\
data List (A : Type 0) : Type 0 where
  | nil : List A
  | cons : (a : A) -> (xs : List A) -> List A
"""

LIST_APPEND = LIST + """\
def append : (A : Type 0) -> List A -> List A -> List A :=
  fun A xs ys => list_elim A (fun _ => List A) ys (fun a x ih => cons A a ih) xs
"""

EQ = """\
def eq_sym : (A : Type 0) -> (x : A) -> (y : A) -> Eq A x y -> Eq A y x :=
  fun A x y p => J A (fun a b _ => Eq A b a) (fun a => refl A a) x y p

def eq_trans : (A : Type 0) -> (x : A) -> (y : A) -> (z : A) -> Eq A x y -> Eq A y z -> Eq A x z :=
  fun A x y z p q => J A (fun a b _ => (c : A) -> Eq A b c -> Eq A a c) (fun a c r => r) x y p z q
"""


def env_of(*texts):
    """Check the concatenation of several program snippets."""
    return check_source("\n".join(texts), "<test>")


def expect_check_error(text, fragment=None, where=None):
    """Assert that checking ``text`` fails, optionally matching message and location."""
    try:
        check_source(text, "<test>")
    except CheckError as error:
        if fragment is not None:
            assert fragment in error.message, "missing %r in %r" % (fragment, error.message)
        if where is not None:
            assert error.where == where, "where is %r, expected %r" % (error.where, where)
        return error
    raise AssertionError("expected a CheckError for:\n%s" % text)


def expect_parse_error(text, fragment=None, line=None, column=None):
    try:
        parse_program(text, "<test>")
    except ParseError as error:
        if fragment is not None:
            assert fragment in error.message, "missing %r in %r" % (fragment, error.message)
        if line is not None:
            assert error.line == line, "line is %d, expected %d" % (error.line, line)
        if column is not None:
            assert error.column == column, "column is %d, expected %d" % (error.column, column)
        return error
    raise AssertionError("expected a ParseError for:\n%s" % text)


def close(env, term, expected=None, expected_fragment=None):
    """Evaluate ``term`` to normal form, unfolding definitions, and return its text."""
    core, _ty = check_term(env, term)
    value = eval_term(env.world, (), core)
    text = format_term(readback(env.world, value, 0, unfold=True))
    if expected is not None:
        assert text == expected, "%r != %r" % (text, expected)
    if expected_fragment is not None:
        assert expected_fragment in text, "%r not in %r" % (expected_fragment, text)
    return text


def infer_text(env, term):
    _core, ty = check_term(env, term)
    return format_term(readback(env.world, ty, 0))


def declared_type(env, name):
    return format_term(env.entries[name].type_core)


def alpha_equal(a, b):
    """Structural equality of core terms up to binder names."""
    if type(a) is not type(b):
        return False
    if isinstance(a, (TVar, TType, TConst)):
        return a == b
    if isinstance(a, TApp):
        return alpha_equal(a.fn, b.fn) and alpha_equal(a.arg, b.arg)
    if isinstance(a, (TPi, TLam)):
        if isinstance(a, TPi):
            return alpha_equal(a.dom, b.dom) and alpha_equal(a.cod, b.cod)
        return alpha_equal(a.body, b.body)
    if isinstance(a, TEq):
        return (
            alpha_equal(a.ty, b.ty)
            and alpha_equal(a.lhs, b.lhs)
            and alpha_equal(a.rhs, b.rhs)
        )
    if isinstance(a, TRefl):
        return alpha_equal(a.ty, b.ty) and alpha_equal(a.term, b.term)
    if isinstance(a, TJ):
        return all(
            alpha_equal(getattr(a, field), getattr(b, field))
            for field in ("ty", "motive", "base", "lhs", "rhs", "proof")
        )
    raise TypeError("not a core term: %r" % (a,))


def roundtrip_term(env, core):
    """Print a core term, parse it back, resolve it and compare up to binder names."""
    text = format_term(core)
    surface = parse_expression(text, "<roundtrip>")
    reparsed = resolve(env, surface, ())
    assert alpha_equal(core, reparsed), "round trip changed the term:\n%s" % text
    return text


def roundtrip_type(env, core):
    """Reparse a printed *type* and make sure the kernel still accepts it."""
    text = format_term(core)
    surface = parse_expression(text, "<roundtrip>")
    reparsed = resolve(env, surface, ())
    kind = infer(env, Context(), reparsed, "the reparsed term")
    assert kind.__class__.__name__ == "VType", "reparsed type has kind %r" % (kind,)
    return text


def run_cli(argv, stdin=None):
    """Run the CLI in-process and capture (exit code, stdout, stderr)."""
    out = io.StringIO()
    err = io.StringIO()
    old_stdin = sys.stdin
    if stdin is not None:
        sys.stdin = io.StringIO(stdin)
    try:
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = cli.main(list(argv))
    finally:
        sys.stdin = old_stdin
    return code, out.getvalue(), err.getvalue()
