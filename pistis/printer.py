"""Turning core terms and surface expressions back into readable text.

The printer produces text that parses back to the same abstract syntax:
application arguments and the arguments of ``Eq``, ``refl`` and ``J`` are
parenthesised whenever they are not atoms, and binders are renamed if the
original name would be shadowed or is missing.
"""

from __future__ import annotations

from .syntax import (
    SApp,
    SEq,
    SJ,
    SLam,
    SName,
    SPi,
    SRefl,
    SType,
    Surface,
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
    uses_var,
)

_PREC = {"arrow": 0, "app": 1, "atom": 2}


def _paren(text, prec, own):
    if own < prec:
        return "(" + text + ")"
    return text


def _fresh(base, used):
    if base == "_" or not base:
        base = "x"
    if base not in used:
        return base
    index = 1
    while "%s%d" % (base, index) in used:
        index += 1
    return "%s%d" % (base, index)


def _binder_name(name, used, referenced):
    """Pick a printable name for a binder, avoiding capture of outer names."""
    if name == "_":
        if not referenced:
            return "_"
        return _fresh("x", used)
    if name in used:
        return _fresh(name, used)
    return name


class _Names:
    """The binder names currently in scope, outermost first."""

    __slots__ = ("items",)

    def __init__(self, items=()):
        self.items = list(items)

    def lookup(self, index):
        position = len(self.items) - 1 - index
        if position < 0:
            raise ValueError("variable %d is not bound by the printed term" % index)
        return self.items[position]

    def pushed(self, name):
        return _Names(self.items + [name])


# ---------------------------------------------------------------------------
# Core terms
# ---------------------------------------------------------------------------


def format_term(term: Term, context=()) -> str:
    """Render a core term as surface-like text.

    ``context`` names the free de Bruijn variables of ``term``: ``context[i]``
    is the name to print for ``TVar(i)``.  The names are given innermost
    first, matching de Bruijn indices.
    """
    return _pt(term, 0, _Names(reversed(list(context))))


def _pt(term, prec, names):
    if isinstance(term, TVar):
        return names.lookup(term.index)
    if isinstance(term, TConst):
        return term.name
    if isinstance(term, TType):
        return "Type %d" % term.level
    if isinstance(term, TLam):
        binders = []
        body = term
        used = set(names.items)
        while isinstance(body, TLam):
            referenced = uses_var(body.body, 0)
            name = _binder_name(body.name, used | {b for b, _ in binders}, referenced)
            binders.append((name, body.name))
            # Inner bodies only see the names chosen so far.
            used = used | {name}
            body = body.body
        parts = []
        inner = names
        for name, _original in binders:
            inner = inner.pushed(name)
        text = "fun %s => %s" % (
            " ".join(name for name, _original in binders),
            _pt(body, 0, inner),
        )
        return _paren(text, prec, _PREC["arrow"])
    if isinstance(term, TPi):
        dependent = uses_var(term.cod, 0)
        if dependent:
            dom = _pt(term.dom, 0, names)
            name = _binder_name(term.name, set(names.items), True)
            cod = _pt(term.cod, 0, names.pushed(name))
            text = "(%s : %s) -> %s" % (name, dom, cod)
        else:
            dom = _pt(term.dom, _PREC["app"], names)
            # The codomain still lives under the binder (its de Bruijn indices
            # are shifted by one), even though the binder is not printed.
            cod = _pt(term.cod, 0, names.pushed("_"))
            text = "%s -> %s" % (dom, cod)
        return _paren(text, prec, _PREC["arrow"])
    if isinstance(term, TApp):
        fn = _pt(term.fn, _PREC["app"], names)
        arg = _pt(term.arg, _PREC["atom"], names)
        return _paren("%s %s" % (fn, arg), prec, _PREC["app"])
    if isinstance(term, TEq):
        text = "Eq %s %s %s" % (
            _pt(term.ty, _PREC["atom"], names),
            _pt(term.lhs, _PREC["atom"], names),
            _pt(term.rhs, _PREC["atom"], names),
        )
        return _paren(text, prec, _PREC["app"])
    if isinstance(term, TRefl):
        text = "refl %s %s" % (
            _pt(term.ty, _PREC["atom"], names),
            _pt(term.term, _PREC["atom"], names),
        )
        return _paren(text, prec, _PREC["app"])
    if isinstance(term, TJ):
        text = "J %s %s %s %s %s %s" % (
            _pt(term.ty, _PREC["atom"], names),
            _pt(term.motive, _PREC["atom"], names),
            _pt(term.base, _PREC["atom"], names),
            _pt(term.lhs, _PREC["atom"], names),
            _pt(term.rhs, _PREC["atom"], names),
            _pt(term.proof, _PREC["atom"], names),
        )
        return _paren(text, prec, _PREC["app"])
    raise TypeError("not a core term: %r" % (term,))


# ---------------------------------------------------------------------------
# Surface expressions
# ---------------------------------------------------------------------------


def format_surface(surface: Surface) -> str:
    """Render a surface expression, keeping the names the user wrote."""
    return _ps(surface, 0)


def _ps(term, prec):
    if isinstance(term, SName):
        return term.name
    if isinstance(term, SType):
        return "Type %d" % term.level
    if isinstance(term, SLam):
        binders = []
        body = term
        while isinstance(body, SLam):
            binders.append(body.name)
            body = body.body
        text = "fun %s => %s" % (" ".join(binders), _ps(body, 0))
        return _paren(text, prec, _PREC["arrow"])
    if isinstance(term, SPi):
        dom = _ps(term.dom, _PREC["app"])
        if term.name == "_":
            text = "%s -> %s" % (dom, _ps(term.cod, 0))
        else:
            text = "(%s : %s) -> %s" % (term.name, dom, _ps(term.cod, 0))
        return _paren(text, prec, _PREC["arrow"])
    if isinstance(term, SApp):
        fn = _ps(term.fn, _PREC["app"])
        arg = _ps(term.arg, _PREC["atom"])
        return _paren("%s %s" % (fn, arg), prec, _PREC["app"])
    if isinstance(term, SEq):
        text = "Eq %s %s %s" % (
            _ps(term.ty, _PREC["atom"]),
            _ps(term.lhs, _PREC["atom"]),
            _ps(term.rhs, _PREC["atom"]),
        )
        return _paren(text, prec, _PREC["app"])
    if isinstance(term, SRefl):
        text = "refl %s %s" % (
            _ps(term.ty, _PREC["atom"]),
            _ps(term.term, _PREC["atom"]),
        )
        return _paren(text, prec, _PREC["app"])
    if isinstance(term, SJ):
        text = "J %s %s %s %s %s %s" % (
            _ps(term.ty, _PREC["atom"]),
            _ps(term.motive, _PREC["atom"]),
            _ps(term.base, _PREC["atom"]),
            _ps(term.lhs, _PREC["atom"]),
            _ps(term.rhs, _PREC["atom"]),
            _ps(term.proof, _PREC["atom"]),
        )
        return _paren(text, prec, _PREC["app"])
    raise TypeError("not a surface expression: %r" % (term,))
