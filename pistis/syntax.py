"""Surface syntax (what the user writes) and core terms (what the kernel checks).

Surface expressions keep names and positions; core terms use de Bruijn indices
for bound variables and plain names for global constants.  A core ``TConst``
may name a data type, a constructor, an eliminator, a definition, or the
built-in ``J``; the environment decides which.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Tuple, Union


# ---------------------------------------------------------------------------
# Surface syntax
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Surface:
    """Marker base class; every surface expression is one of the classes below."""


@dataclass(frozen=True)
class SName(Surface):
    name: str
    line: int = field(default=0, compare=False)
    column: int = field(default=0, compare=False)


@dataclass(frozen=True)
class SType(Surface):
    level: int = 0
    line: int = field(default=0, compare=False)
    column: int = field(default=0, compare=False)


@dataclass(frozen=True)
class SPi(Surface):
    name: str
    dom: Surface
    cod: Surface


@dataclass(frozen=True)
class SLam(Surface):
    name: str
    body: Surface


@dataclass(frozen=True)
class SApp(Surface):
    fn: Surface
    arg: Surface


@dataclass(frozen=True)
class SEq(Surface):
    ty: Surface
    lhs: Surface
    rhs: Surface


@dataclass(frozen=True)
class SRefl(Surface):
    ty: Surface
    term: Surface


@dataclass(frozen=True)
class SJ(Surface):
    ty: Surface
    motive: Surface
    base: Surface
    lhs: Surface
    rhs: Surface
    proof: Surface


@dataclass(frozen=True)
class DataDecl:
    name: str
    params: Tuple[Tuple[str, Surface], ...]
    sort_level: int
    ctors: Tuple[Tuple[str, Surface], ...]
    line: int = field(default=0, compare=False)


@dataclass(frozen=True)
class DefDecl:
    name: str
    type: Surface
    body: Surface
    line: int = field(default=0, compare=False)


Decl = Union[DataDecl, DefDecl]


@dataclass(frozen=True)
class Program:
    decls: Tuple[Decl, ...]


# ---------------------------------------------------------------------------
# Core terms
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Term:
    """Marker base class; every core term is one of the classes below."""


@dataclass(frozen=True)
class TVar(Term):
    index: int


@dataclass(frozen=True)
class TType(Term):
    level: int


@dataclass(frozen=True)
class TPi(Term):
    name: str
    dom: Term
    cod: Term


@dataclass(frozen=True)
class TLam(Term):
    name: str
    body: Term


@dataclass(frozen=True)
class TApp(Term):
    fn: Term
    arg: Term


@dataclass(frozen=True)
class TConst(Term):
    name: str


@dataclass(frozen=True)
class TEq(Term):
    ty: Term
    lhs: Term
    rhs: Term


@dataclass(frozen=True)
class TRefl(Term):
    ty: Term
    term: Term


@dataclass(frozen=True)
class TJ(Term):
    ty: Term
    motive: Term
    base: Term
    lhs: Term
    rhs: Term
    proof: Term


def apply_many(fn: Term, args) -> Term:
    """Apply ``fn`` to ``args`` from left to right."""
    result = fn
    for arg in args:
        result = TApp(result, arg)
    return result


def shift(term: Term, amount: int, cutoff: int = 0) -> Term:
    """Raise every free de Bruijn index >= cutoff by ``amount``.

    ``shift(t, 2)`` embeds ``t`` two binders deeper.  With ``cutoff`` the
    indices below the cutoff are left alone, which is what is needed while
    walking under binders.
    """
    if amount == 0:
        return term
    if isinstance(term, TVar):
        if term.index >= cutoff:
            return TVar(term.index + amount)
        return term
    if isinstance(term, TType):
        return term
    if isinstance(term, TConst):
        return term
    if isinstance(term, TApp):
        return TApp(
            shift(term.fn, amount, cutoff),
            shift(term.arg, amount, cutoff),
        )
    if isinstance(term, TPi):
        return TPi(
            term.name,
            shift(term.dom, amount, cutoff),
            shift(term.cod, amount, cutoff + 1),
        )
    if isinstance(term, TLam):
        return TLam(term.name, shift(term.body, amount, cutoff + 1))
    if isinstance(term, TEq):
        return TEq(
            shift(term.ty, amount, cutoff),
            shift(term.lhs, amount, cutoff),
            shift(term.rhs, amount, cutoff),
        )
    if isinstance(term, TRefl):
        return TRefl(shift(term.ty, amount, cutoff), shift(term.term, amount, cutoff))
    if isinstance(term, TJ):
        return TJ(
            shift(term.ty, amount, cutoff),
            shift(term.motive, amount, cutoff),
            shift(term.base, amount, cutoff),
            shift(term.lhs, amount, cutoff),
            shift(term.rhs, amount, cutoff),
            shift(term.proof, amount, cutoff),
        )
    raise TypeError("not a core term: %r" % (term,))


def uses_var(term: Term, index: int) -> bool:
    """Whether the variable with the given de Bruijn index occurs free in ``term``.

    Under a binder the index we are looking for goes up by one, since the new
    binder takes index 0.
    """
    if isinstance(term, TVar):
        return term.index == index
    if isinstance(term, (TType, TConst)):
        return False
    if isinstance(term, TApp):
        return uses_var(term.fn, index) or uses_var(term.arg, index)
    if isinstance(term, TPi):
        return uses_var(term.dom, index) or uses_var(term.cod, index + 1)
    if isinstance(term, TLam):
        return uses_var(term.body, index + 1)
    if isinstance(term, TEq):
        return (
            uses_var(term.ty, index)
            or uses_var(term.lhs, index)
            or uses_var(term.rhs, index)
        )
    if isinstance(term, TRefl):
        return uses_var(term.ty, index) or uses_var(term.term, index)
    if isinstance(term, TJ):
        return (
            uses_var(term.ty, index)
            or uses_var(term.motive, index)
            or uses_var(term.base, index)
            or uses_var(term.lhs, index)
            or uses_var(term.rhs, index)
            or uses_var(term.proof, index)
        )
    raise TypeError("not a core term: %r" % (term,))
