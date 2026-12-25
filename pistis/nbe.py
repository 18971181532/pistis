"""Normalization by evaluation: values, evaluation, conversion, readback.

The kernel never substitutes into terms.  It evaluates them into a semantic
domain in which:

* a function is a closure (an environment plus a body),
* a data type applied to its parameters is a ``VData``,
* a constructor applied to its parameters and arguments is a ``VCtor``,
* an eliminator applied to a constructor reduces on the spot (iota),
* ``J`` applied to ``refl`` reduces on the spot,
* a definition stays as a named neutral (``HDef``) until conversion or iota
  needs to see through it (``force_whnf``).

Conversion compares values directly, with eta for functions, and readback
turns a value into a core term again.
"""

from __future__ import annotations

import itertools
from dataclasses import dataclass
from typing import Tuple

from .errors import InternalError
from .syntax import (
    TApp,
    TConst,
    TEq,
    TJ,
    TLam,
    TPi,
    TRefl,
    TType,
    TVar,
    Term,
)


# ---------------------------------------------------------------------------
# Metadata the evaluator needs about global names
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class DataMeta:
    name: str
    nparams: int


@dataclass(frozen=True)
class CtorMeta:
    name: str
    data: str
    nparams: int
    nargs: int

    @property
    def arity(self):
        return self.nparams + self.nargs


@dataclass(frozen=True)
class ElimMeta:
    name: str
    data: str
    nparams: int
    ctor_names: Tuple[str, ...]
    flags: Tuple[Tuple[bool, ...], ...]

    @property
    def arity(self):
        return self.nparams + 1 + len(self.ctor_names) + 1

    def ctor_index(self, name):
        for index, ctor in enumerate(self.ctor_names):
            if ctor == name:
                return index
        return None


class World:
    """Everything the evaluator knows: shapes of data types and definition bodies."""

    def __init__(self):
        self.datas = {}
        self.ctors = {}
        self.elims = {}
        self.def_values = {}

    def add_data(self, meta):
        self.datas[meta.name] = meta

    def add_ctor(self, meta):
        self.ctors[meta.name] = meta

    def add_elim(self, meta):
        self.elims[meta.name] = meta

    def add_def(self, name, value):
        self.def_values[name] = value


# ---------------------------------------------------------------------------
# Values
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Value:
    """Marker base class for semantic values."""


@dataclass(frozen=True)
class VType(Value):
    level: int


@dataclass(frozen=True)
class Closure:
    env: Tuple[Value, ...]
    body: Term
    name: str


@dataclass(frozen=True)
class VPi(Value):
    name: str
    dom: Value
    cod: Closure


@dataclass(frozen=True)
class VLam(Value):
    name: str
    body: Closure


@dataclass(frozen=True)
class VData(Value):
    name: str
    params: Tuple[Value, ...]


@dataclass(frozen=True)
class VCtor(Value):
    data: str
    name: str
    params: Tuple[Value, ...]
    args: Tuple[Value, ...]


@dataclass(frozen=True)
class VEq(Value):
    ty: Value
    lhs: Value
    rhs: Value


@dataclass(frozen=True)
class VRefl(Value):
    ty: Value
    term: Value


@dataclass(frozen=True)
class Head:
    """Marker base class for the head of a neutral value."""


@dataclass(frozen=True)
class HVar(Head):
    level: int


@dataclass(frozen=True)
class HConst(Head):
    name: str


@dataclass(frozen=True)
class HDef(Head):
    name: str


@dataclass(frozen=True)
class VNeutral(Value):
    head: Head
    spine: Tuple[Value, ...]


def _mk_neutral(head, spine=()):
    return VNeutral(head, tuple(spine))


# ---------------------------------------------------------------------------
# Evaluation
# ---------------------------------------------------------------------------


def apply_closure(world: World, closure: Closure, arg: Value) -> Value:
    return eval_term(world, (arg,) + closure.env, closure.body)


def eval_term(world: World, env: Tuple[Value, ...], term: Term) -> Value:
    if isinstance(term, TVar):
        try:
            return env[term.index]
        except IndexError:
            raise InternalError("de Bruijn index %d is out of range" % term.index)
    if isinstance(term, TConst):
        return _eval_const(world, term.name)
    if isinstance(term, TType):
        return VType(term.level)
    if isinstance(term, TPi):
        return VPi(term.name, eval_term(world, env, term.dom), Closure(env, term.cod, term.name))
    if isinstance(term, TLam):
        return VLam(term.name, Closure(env, term.body, term.name))
    if isinstance(term, TApp):
        fn = eval_term(world, env, term.fn)
        arg = eval_term(world, env, term.arg)
        return vapp(world, fn, arg)
    if isinstance(term, TEq):
        return VEq(
            eval_term(world, env, term.ty),
            eval_term(world, env, term.lhs),
            eval_term(world, env, term.rhs),
        )
    if isinstance(term, TRefl):
        return VRefl(eval_term(world, env, term.ty), eval_term(world, env, term.term))
    if isinstance(term, TJ):
        value = _mk_neutral(HConst("J"))
        for part in (term.ty, term.motive, term.base, term.lhs, term.rhs, term.proof):
            value = vapp(world, value, eval_term(world, env, part))
        return value
    raise InternalError("cannot evaluate %r" % (term,))


def _eval_const(world: World, name: str) -> Value:
    if name == "J":
        return _mk_neutral(HConst("J"))
    if name in world.def_values:
        return _mk_neutral(HDef(name))
    ctor = world.ctors.get(name)
    if ctor is not None:
        if ctor.arity == 0:
            return VCtor(ctor.data, name, (), ())
        return _mk_neutral(HConst(name))
    data = world.datas.get(name)
    if data is not None:
        if data.nparams == 0:
            return VData(name, ())
        return _mk_neutral(HConst(name))
    if name in world.elims:
        return _mk_neutral(HConst(name))
    raise InternalError("unknown global constant %r" % name)


def vapp(world: World, value: Value, arg: Value) -> Value:
    """Apply a value to one more argument."""
    if isinstance(value, VLam):
        return apply_closure(world, value.body, arg)
    if isinstance(value, VNeutral):
        spine = value.spine + (arg,)
        head = value.head
        if isinstance(head, HConst):
            name = head.name
            if name == "J":
                if len(spine) == 6:
                    return _try_j(world, spine)
                return VNeutral(head, spine)
            ctor = world.ctors.get(name)
            if ctor is not None and len(spine) == ctor.arity:
                return VCtor(ctor.data, name, spine[: ctor.nparams], spine[ctor.nparams :])
            data = world.datas.get(name)
            if data is not None and len(spine) == data.nparams:
                return VData(name, spine)
            elim = world.elims.get(name)
            if elim is not None and len(spine) == elim.arity:
                return _try_iota(world, elim, spine)
        return VNeutral(head, spine)
    raise InternalError("attempted to apply a non-function value %r" % (value,))


def _try_j(world: World, spine: Tuple[Value, ...]) -> Value:
    ty, _motive, base, lhs, rhs, proof = spine
    witness = force_whnf(world, proof)
    if isinstance(witness, VRefl):
        if (
            conv(world, witness.ty, ty)
            and conv(world, witness.term, lhs)
            and conv(world, witness.term, rhs)
        ):
            return vapp(world, base, witness.term)
    return VNeutral(HConst("J"), spine)


def _eliminate(world: World, meta: ElimMeta, params, motive, methods, target) -> Value:
    value = _mk_neutral(HConst(meta.name))
    for part in tuple(params) + (motive,) + tuple(methods) + (target,):
        value = vapp(world, value, part)
    return value


def _try_iota(world: World, meta: ElimMeta, spine: Tuple[Value, ...]) -> Value:
    nparams = meta.nparams
    params = spine[:nparams]
    motive = spine[nparams]
    methods = spine[nparams + 1 : nparams + 1 + len(meta.ctor_names)]
    target = spine[-1]
    scrutinee = force_whnf(world, target)
    if isinstance(scrutinee, VCtor) and scrutinee.data == meta.data:
        index = meta.ctor_index(scrutinee.name)
        if index is not None:
            method = methods[index]
            flags = meta.flags[index]
            result = method
            for arg, recursive in zip(scrutinee.args, flags):
                result = vapp(world, result, arg)
                if recursive:
                    hole = _eliminate(world, meta, params, motive, methods, arg)
                    result = vapp(world, result, hole)
            return result
    return VNeutral(HConst(meta.name), spine)


def force_whnf(world: World, value: Value) -> Value:
    """Unfold definition heads until the value is no longer a definition application."""
    steps = 0
    while isinstance(value, VNeutral) and isinstance(value.head, HDef):
        body = world.def_values.get(value.head.name)
        if body is None:
            raise InternalError("unknown definition %r" % value.head.name)
        result = body
        for arg in value.spine:
            result = vapp(world, result, arg)
        value = result
        steps += 1
        if steps > 10000:
            raise InternalError("definition unfolding did not terminate")
    return value


# ---------------------------------------------------------------------------
# Conversion
# ---------------------------------------------------------------------------

_fresh_levels = itertools.count(1_000_000)


def fresh_variable(prefix="x"):
    return VNeutral(HVar(next(_fresh_levels)), ())


def conv(world: World, a: Value, b: Value) -> bool:
    """Definitional equality of two values."""
    a = force_whnf(world, a)
    b = force_whnf(world, b)

    if isinstance(a, VPi) and isinstance(b, VPi):
        if not conv(world, a.dom, b.dom):
            return False
        fresh = fresh_variable()
        return conv(
            world,
            apply_closure(world, a.cod, fresh),
            apply_closure(world, b.cod, fresh),
        )
    if isinstance(a, VLam) or isinstance(b, VLam):
        if isinstance(a, VPi) or isinstance(b, VPi):
            return False
        fresh = fresh_variable()
        if isinstance(a, VLam):
            left = apply_closure(world, a.body, fresh)
        elif isinstance(a, VNeutral):
            left = vapp(world, a, fresh)
        else:
            return False
        if isinstance(b, VLam):
            right = apply_closure(world, b.body, fresh)
        elif isinstance(b, VNeutral):
            right = vapp(world, b, fresh)
        else:
            return False
        return conv(world, left, right)

    if type(a) is not type(b):
        return False
    if isinstance(a, VType):
        return a.level == b.level
    if isinstance(a, VData):
        return (
            a.name == b.name
            and len(a.params) == len(b.params)
            and all(conv(world, x, y) for x, y in zip(a.params, b.params))
        )
    if isinstance(a, VCtor):
        return (
            a.data == b.data
            and a.name == b.name
            and len(a.params) == len(b.params)
            and len(a.args) == len(b.args)
            and all(conv(world, x, y) for x, y in zip(a.params, b.params))
            and all(conv(world, x, y) for x, y in zip(a.args, b.args))
        )
    if isinstance(a, VEq):
        return (
            conv(world, a.ty, b.ty)
            and conv(world, a.lhs, b.lhs)
            and conv(world, a.rhs, b.rhs)
        )
    if isinstance(a, VRefl):
        return conv(world, a.ty, b.ty) and conv(world, a.term, b.term)
    if isinstance(a, VNeutral):
        if a.head != b.head:
            return False
        if len(a.spine) != len(b.spine):
            return False
        return all(conv(world, x, y) for x, y in zip(a.spine, b.spine))
    if isinstance(a, VPi) or isinstance(a, VLam):
        # Handled above; kept for completeness.
        return False
    return False


# ---------------------------------------------------------------------------
# Readback
# ---------------------------------------------------------------------------


def _apply_term(fn: Term, args) -> Term:
    result = fn
    for arg in args:
        result = TApp(result, arg)
    return result


def readback(world: World, value: Value, depth: int = 0, unfold: bool = False) -> Term:
    """Turn a value into a core term using de Bruijn indices valid at ``depth``.

    With ``unfold=True`` definition heads are unfolded first, so the result is
    the full normal form (used by ``pistis eval``).  With the default
    ``unfold=False`` an applied definition stays as its name, which keeps
    types readable.
    """
    if unfold:
        value = force_whnf(world, value)
    if isinstance(value, VType):
        return TType(value.level)
    if isinstance(value, VPi):
        fresh = VNeutral(HVar(depth), ())
        dom = readback(world, value.dom, depth, unfold)
        cod = readback(world, apply_closure(world, value.cod, fresh), depth + 1, unfold)
        return TPi(value.name, dom, cod)
    if isinstance(value, VLam):
        fresh = VNeutral(HVar(depth), ())
        body = readback(world, apply_closure(world, value.body, fresh), depth + 1, unfold)
        return TLam(value.name, body)
    if isinstance(value, VData):
        return _apply_term(
            TConst(value.name),
            [readback(world, p, depth, unfold) for p in value.params],
        )
    if isinstance(value, VCtor):
        args = [readback(world, p, depth, unfold) for p in value.params]
        args.extend(readback(world, a, depth, unfold) for a in value.args)
        return _apply_term(TConst(value.name), args)
    if isinstance(value, VEq):
        return TEq(
            readback(world, value.ty, depth, unfold),
            readback(world, value.lhs, depth, unfold),
            readback(world, value.rhs, depth, unfold),
        )
    if isinstance(value, VRefl):
        return TRefl(
            readback(world, value.ty, depth, unfold),
            readback(world, value.term, depth, unfold),
        )
    if isinstance(value, VNeutral):
        head = value.head
        spine = list(value.spine)
        if isinstance(head, HVar):
            index = depth - head.level - 1
            if index < 0:
                raise InternalError("cannot read back a free variable at level %d" % head.level)
            term = TVar(index)
        elif isinstance(head, HConst) and head.name == "J" and len(spine) >= 6:
            term = TJ(
                readback(world, spine[0], depth, unfold),
                readback(world, spine[1], depth, unfold),
                readback(world, spine[2], depth, unfold),
                readback(world, spine[3], depth, unfold),
                readback(world, spine[4], depth, unfold),
                readback(world, spine[5], depth, unfold),
            )
            spine = spine[6:]
        elif isinstance(head, (HConst, HDef)):
            term = TConst(head.name)
        else:
            raise InternalError("cannot read back head %r" % (head,))
        return _apply_term(term, [readback(world, arg, depth, unfold) for arg in spine])
    raise InternalError("cannot read back value %r" % (value,))
