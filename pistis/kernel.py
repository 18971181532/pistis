"""The kernel: global environment, bidirectional type checking, data types.

Everything the checker trusts lives in this file and in ``nbe.py``.  The rules
are the usual ones for a predicative dependent type theory with:

* universes ``Type l`` with ``Type l : Type (l + 1)``,
* dependent functions ``(x : A) -> B`` with beta and eta,
* first-order inductive data types living in ``Type 0`` (parameters allowed,
  strictly positive direct recursive arguments only), with generated
  eliminators whose motives land in ``Type 0``,
* an identity type ``Eq A x y`` with ``refl A x`` and the eliminator ``J``
  (whose motive also lands in ``Type 0``),
* transparent, non-recursive definitions.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Optional, Tuple

from .errors import CheckError, InternalError
from .nbe import (
    CtorMeta,
    DataMeta,
    ElimMeta,
    HConst,
    HVar,
    VData,
    VEq,
    VLam,
    VNeutral,
    VPi,
    VRefl,
    VType,
    Value,
    VCtor,
    World,
    apply_closure,
    conv,
    eval_term,
    force_whnf,
    fresh_variable,
    readback,
    vapp,
)
from .parser import parse_expression, parse_program
from .printer import format_term
from .syntax import (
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
    Program,
    shift,
    uses_var,
)


# ---------------------------------------------------------------------------
# Global entries
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class DataEntry:
    name: str
    param_names: Tuple[str, ...]
    param_type_cores: Tuple[Term, ...]
    ctor_names: Tuple[str, ...]
    elim_name: str
    type_core: Term
    type_value: Value


@dataclass(frozen=True)
class CtorEntry:
    name: str
    data: str
    nparams: int
    nargs: int
    flags: Tuple[bool, ...]
    type_core: Term
    type_value: Value


@dataclass(frozen=True)
class ElimEntry:
    name: str
    data: str
    nparams: int
    ctor_names: Tuple[str, ...]
    type_core: Term
    type_value: Value


@dataclass(frozen=True)
class DefEntry:
    name: str
    type_core: Term
    type_value: Value
    body_core: Term
    body_value: Value


class Environment:
    """The global signature built up by checking declarations in order."""

    def __init__(self):
        self.world = World()
        self.entries = {}
        self.order = []  # ("data" | "def", name) in declaration order

    def has(self, name):
        return name in self.entries

    def get(self, name):
        return self.entries.get(name)


# ---------------------------------------------------------------------------
# Local contexts and small helpers
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Context:
    """Local variables, newest first (index 0 is the most recent binder)."""

    binders: Tuple[Tuple[str, Value], ...] = ()

    @property
    def depth(self):
        return len(self.binders)

    def bind(self, name, ty):
        return Context(((name, ty),) + self.binders)

    def lookup(self, index):
        if index < 0 or index >= len(self.binders):
            return None
        return self.binders[index][1]

    def env(self):
        depth = len(self.binders)
        return tuple(VNeutral(HVar(depth - 1 - i), ()) for i in range(depth))

    def names(self):
        return tuple(name for name, _type in self.binders)


def show_value(world: World, value: Value, ctx: Optional[Context] = None) -> str:
    depth = 0 if ctx is None else ctx.depth
    names = () if ctx is None else ctx.names()
    term = readback(world, value, depth)
    return format_term(term, context=names)


def _fresh_name(base, used):
    if base == "_" or not base:
        base = "x"
    if base not in used:
        return base
    index = 1
    while "%s%d" % (base, index) in used:
        index += 1
    return "%s%d" % (base, index)


# ---------------------------------------------------------------------------
# Name resolution: surface expression -> core term
# ---------------------------------------------------------------------------


def resolve(env: Environment, expr: Surface, scope=()) -> Term:
    """Resolve names in a surface expression; ``scope`` is outermost first."""
    if isinstance(expr, SName):
        name = expr.name
        for position in range(len(scope) - 1, -1, -1):
            if scope[position] == name:
                return TVar(len(scope) - 1 - position)
        if env.has(name):
            return TConst(name)
        raise CheckError("unknown name '%s'" % name)
    if isinstance(expr, SType):
        return TType(expr.level)
    if isinstance(expr, SPi):
        dom = resolve(env, expr.dom, scope)
        cod = resolve(env, expr.cod, scope + (expr.name,))
        return TPi(expr.name, dom, cod)
    if isinstance(expr, SLam):
        return TLam(expr.name, resolve(env, expr.body, scope + (expr.name,)))
    if isinstance(expr, SApp):
        return TApp(resolve(env, expr.fn, scope), resolve(env, expr.arg, scope))
    if isinstance(expr, SEq):
        return TEq(
            resolve(env, expr.ty, scope),
            resolve(env, expr.lhs, scope),
            resolve(env, expr.rhs, scope),
        )
    if isinstance(expr, SRefl):
        return TRefl(resolve(env, expr.ty, scope), resolve(env, expr.term, scope))
    if isinstance(expr, SJ):
        return TJ(
            resolve(env, expr.ty, scope),
            resolve(env, expr.motive, scope),
            resolve(env, expr.base, scope),
            resolve(env, expr.lhs, scope),
            resolve(env, expr.rhs, scope),
            resolve(env, expr.proof, scope),
        )
    raise InternalError("cannot resolve %r" % (expr,))


# ---------------------------------------------------------------------------
# Bidirectional type checking
# ---------------------------------------------------------------------------


def infer(env: Environment, ctx: Context, term: Term, subject="this term") -> Value:
    world = env.world

    if isinstance(term, TVar):
        ty = ctx.lookup(term.index)
        if ty is None:
            raise InternalError("de Bruijn index %d is not in scope" % term.index)
        return ty

    if isinstance(term, TConst):
        entry = env.get(term.name)
        if entry is None:
            raise InternalError("unknown constant %r" % term.name)
        return entry.type_value

    if isinstance(term, TType):
        return VType(term.level + 1)

    if isinstance(term, TPi):
        dom_ty = force_whnf(world, infer(env, ctx, term.dom, "the domain of the function type"))
        if not isinstance(dom_ty, VType):
            raise CheckError(
                "the domain of a function type must be a type, but it has type %s"
                % show_value(world, dom_ty, ctx)
            )
        dom_value = eval_term(world, ctx.env(), term.dom)
        inner = ctx.bind(term.name, dom_value)
        cod_ty = force_whnf(world, infer(env, inner, term.cod, "the codomain of the function type"))
        if not isinstance(cod_ty, VType):
            raise CheckError(
                "the codomain of a function type must be a type, but it has type %s"
                % show_value(world, cod_ty, inner)
            )
        return VType(max(dom_ty.level, cod_ty.level))

    if isinstance(term, TLam):
        raise CheckError("cannot infer the type of an unannotated function")

    if isinstance(term, TApp):
        fn_ty = force_whnf(world, infer(env, ctx, term.fn, "the function"))
        if not isinstance(fn_ty, VPi):
            raise CheckError(
                "cannot apply a term of type %s, because it is not a function type"
                % show_value(world, fn_ty, ctx)
            )
        check(env, ctx, term.arg, fn_ty.dom, "the argument")
        arg_value = eval_term(world, ctx.env(), term.arg)
        return apply_closure(world, fn_ty.cod, arg_value)

    if isinstance(term, TEq):
        ty_ty = force_whnf(world, infer(env, ctx, term.ty, "the type argument of Eq"))
        if not isinstance(ty_ty, VType):
            raise CheckError(
                "the first argument of Eq must be a type, but it has type %s"
                % show_value(world, ty_ty, ctx)
            )
        ty_value = eval_term(world, ctx.env(), term.ty)
        check(env, ctx, term.lhs, ty_value, "the left side of Eq")
        check(env, ctx, term.rhs, ty_value, "the right side of Eq")
        return VType(ty_ty.level)

    if isinstance(term, TRefl):
        ty_ty = force_whnf(world, infer(env, ctx, term.ty, "the type argument of refl"))
        if not isinstance(ty_ty, VType):
            raise CheckError(
                "the first argument of refl must be a type, but it has type %s"
                % show_value(world, ty_ty, ctx)
            )
        ty_value = eval_term(world, ctx.env(), term.ty)
        check(env, ctx, term.term, ty_value, "the term argument of refl")
        value = eval_term(world, ctx.env(), term.term)
        return VEq(ty_value, value, value)

    if isinstance(term, TJ):
        ty_ty = force_whnf(world, infer(env, ctx, term.ty, "the type argument of J"))
        if not isinstance(ty_ty, VType):
            raise CheckError(
                "the first argument of J must be a type, but it has type %s"
                % show_value(world, ty_ty, ctx)
            )
        ty_value = eval_term(world, ctx.env(), term.ty)

        # motive : (x y : A) -> Eq A x y -> Type 0
        motive_ty_core = TPi(
            "x",
            term.ty,
            TPi(
                "y",
                shift(term.ty, 1),
                TPi("_", TEq(shift(term.ty, 2), TVar(1), TVar(0)), TType(0)),
            ),
        )
        motive_ty_value = eval_term(world, ctx.env(), motive_ty_core)
        check(env, ctx, term.motive, motive_ty_value, "the motive of J")
        motive_value = eval_term(world, ctx.env(), term.motive)

        # base : (x : A) -> motive x x (refl A x)
        base_ty_core = TPi(
            "x",
            term.ty,
            TApp(
                TApp(
                    TApp(shift(term.motive, 1), TVar(0)),
                    TVar(0),
                ),
                TRefl(shift(term.ty, 1), TVar(0)),
            ),
        )
        base_ty_value = eval_term(world, ctx.env(), base_ty_core)
        check(env, ctx, term.base, base_ty_value, "the base case of J")
        base_value = eval_term(world, ctx.env(), term.base)

        check(env, ctx, term.lhs, ty_value, "the left index of J")
        check(env, ctx, term.rhs, ty_value, "the right index of J")
        lhs_value = eval_term(world, ctx.env(), term.lhs)
        rhs_value = eval_term(world, ctx.env(), term.rhs)

        proof_ty = VEq(ty_value, lhs_value, rhs_value)
        check(env, ctx, term.proof, proof_ty, "the proof argument of J")
        proof_value = eval_term(world, ctx.env(), term.proof)

        result = vapp(world, vapp(world, vapp(world, motive_value, lhs_value), rhs_value), proof_value)
        return result

    raise InternalError("cannot infer the type of %r" % (term,))


def check(env: Environment, ctx: Context, term: Term, expected: Value, subject="this term") -> None:
    world = env.world
    expected = force_whnf(world, expected)

    if isinstance(term, TLam):
        if not isinstance(expected, VPi):
            raise CheckError(
                "%s is a function, but the expected type %s is not a function type"
                % (subject, show_value(world, expected, ctx))
            )
        inner = ctx.bind(term.name, expected.dom)
        fresh = VNeutral(HVar(ctx.depth), ())
        body_expected = apply_closure(world, expected.cod, fresh)
        check(env, inner, term.body, body_expected, "the body of the function")
        return

    inferred = infer(env, ctx, term, subject)
    if not conv(world, inferred, expected):
        raise CheckError(
            "%s has type %s, which is not %s"
            % (subject, show_value(world, inferred, ctx), show_value(world, expected, ctx))
        )


# ---------------------------------------------------------------------------
# Helpers for data declarations
# ---------------------------------------------------------------------------


def eliminator_name(data_name: str) -> str:
    """The generated eliminator for ``Nat`` is ``nat_elim``; for ``List``, ``list_elim``."""
    if not data_name:
        return "_elim"
    return data_name[0].lower() + data_name[1:] + "_elim"


def to_surface(term: Term, scope=(), avoid=frozenset()) -> Surface:
    """Convert a core term back to surface syntax, naming binders to avoid capture.

    ``scope`` names the free variables, outermost first.  New binders inside
    the term are renamed so that they never collide with ``scope`` or with any
    name in ``avoid`` (normally every global name).
    """
    if isinstance(term, TVar):
        position = len(scope) - 1 - term.index
        if position < 0:
            raise InternalError("cannot convert an unbound variable to surface syntax")
        return SName(scope[position])
    if isinstance(term, TConst):
        return SName(term.name)
    if isinstance(term, TType):
        return SType(term.level)
    if isinstance(term, TApp):
        return SApp(to_surface(term.fn, scope, avoid), to_surface(term.arg, scope, avoid))
    if isinstance(term, TPi):
        dom = to_surface(term.dom, scope, avoid)
        referenced = uses_var(term.cod, 0)
        name = _internal_binder(term.name, scope, avoid, referenced)
        cod = to_surface(term.cod, scope + (name,), avoid)
        return SPi(name, dom, cod)
    if isinstance(term, TLam):
        referenced = uses_var(term.body, 0)
        name = _internal_binder(term.name, scope, avoid, referenced)
        body = to_surface(term.body, scope + (name,), avoid)
        return SLam(name, body)
    if isinstance(term, TEq):
        return SEq(
            to_surface(term.ty, scope, avoid),
            to_surface(term.lhs, scope, avoid),
            to_surface(term.rhs, scope, avoid),
        )
    if isinstance(term, TRefl):
        return SRefl(to_surface(term.ty, scope, avoid), to_surface(term.term, scope, avoid))
    if isinstance(term, TJ):
        return SJ(
            to_surface(term.ty, scope, avoid),
            to_surface(term.motive, scope, avoid),
            to_surface(term.base, scope, avoid),
            to_surface(term.lhs, scope, avoid),
            to_surface(term.rhs, scope, avoid),
            to_surface(term.proof, scope, avoid),
        )
    raise InternalError("cannot convert %r to surface syntax" % (term,))


def _internal_binder(name, scope, avoid, referenced):
    if name == "_" and not referenced:
        return "_"
    used = set(scope) | set(avoid)
    return _fresh_name(name, used)


def _mentions_data(world: World, value: Value, target: str) -> bool:
    """Whether the data type ``target`` occurs anywhere in the value."""
    value = force_whnf(world, value)
    if isinstance(value, VData):
        if value.name == target:
            return True
        return any(_mentions_data(world, p, target) for p in value.params)
    if isinstance(value, VCtor):
        if value.data == target:
            return True
        return any(_mentions_data(world, p, target) for p in value.params) or any(
            _mentions_data(world, a, target) for a in value.args
        )
    if isinstance(value, VPi):
        if _mentions_data(world, value.dom, target):
            return True
        return _mentions_data(world, apply_closure(world, value.cod, fresh_variable()), target)
    if isinstance(value, VLam):
        return _mentions_data(world, apply_closure(world, value.body, fresh_variable()), target)
    if isinstance(value, VNeutral):
        if isinstance(value.head, HConst) and value.head.name == target:
            return True
        return any(_mentions_data(world, a, target) for a in value.spine)
    if isinstance(value, VEq):
        return (
            _mentions_data(world, value.ty, target)
            or _mentions_data(world, value.lhs, target)
            or _mentions_data(world, value.rhs, target)
        )
    if isinstance(value, VRefl):
        return _mentions_data(world, value.ty, target) or _mentions_data(world, value.term, target)
    return False


def _apply_surface(fn: Surface, args) -> Surface:
    result = fn
    for arg in args:
        result = SApp(result, arg)
    return result


# ---------------------------------------------------------------------------
# Adding declarations to the environment
# ---------------------------------------------------------------------------


def add_data(env: Environment, decl: DataDecl) -> None:
    world = env.world
    name = decl.name
    if env.has(name):
        raise CheckError("the name '%s' is already declared" % name)
    if decl.sort_level != 0:
        raise CheckError(
            "data type '%s' must live in Type 0, not Type %d" % (name, decl.sort_level)
        )

    param_names = [param for param, _surface in decl.params]
    if len(set(param_names)) != len(param_names):
        seen = set()
        for param in param_names:
            if param in seen:
                raise CheckError(
                    "the parameter '%s' is used twice in the header of data type '%s'"
                    % (param, name)
                )
            seen.add(param)
    for param in param_names:
        if param == name:
            raise CheckError(
                "the parameter '%s' has the same name as data type '%s'" % (param, name)
            )

    ctor_names = [ctor for ctor, _surface in decl.ctors]
    elim_name = eliminator_name(name)

    seen = set(env.entries)
    if elim_name in seen:
        raise CheckError(
            "the name '%s', needed for the eliminator of data type '%s', is already declared"
            % (elim_name, name)
        )
    seen.add(elim_name)
    for ctor in ctor_names:
        if ctor in seen:
            raise CheckError(
                "the constructor '%s' of data type '%s' has a name that is already in use"
                % (ctor, name)
            )
        if ctor in param_names:
            raise CheckError(
                "the constructor '%s' of data type '%s' has the same name as a parameter"
                % (ctor, name)
            )
        seen.add(ctor)

    # Check the parameter telescope.
    ctx = Context()
    param_type_cores = []
    for param, surface in decl.params:
        core = resolve(env, surface, tuple(param_names[: len(param_type_cores)]))
        ty = force_whnf(world, infer(env, ctx, core, "the type of parameter '%s'" % param))
        if not isinstance(ty, VType):
            raise CheckError(
                "the type of parameter '%s' of data type '%s' must be a type, but it has type %s"
                % (param, name, show_value(world, ty, ctx))
            )
        param_type_cores.append(core)
        ctx = ctx.bind(param, eval_term(world, ctx.env(), core))

    # The kind of the data type: (p1 : A1) -> ... -> (pk : Ak) -> Type 0
    data_type_core = TType(0)
    for param, core in reversed(list(zip(param_names, param_type_cores))):
        data_type_core = TPi(param, core, data_type_core)
    data_type_value = eval_term(world, (), data_type_core)

    saved_entries = dict(env.entries)
    saved_datas = dict(world.datas)
    saved_ctors = dict(world.ctors)
    saved_elims = dict(world.elims)
    try:
        data_entry = DataEntry(
            name=name,
            param_names=tuple(param_names),
            param_type_cores=tuple(param_type_cores),
            ctor_names=tuple(ctor_names),
            elim_name=elim_name,
            type_core=data_type_core,
            type_value=data_type_value,
        )
        env.entries[name] = data_entry
        world.add_data(DataMeta(name, len(param_names)))

        param_neutrals = [VNeutral(HVar(level), ()) for level in range(len(param_names))]
        scope_params = tuple(param_names)
        avoid = frozenset(env.entries)

        # Every constructor is checked and registered next; its shape is saved for
        # the eliminator.
        ctor_shapes = []
        for ctor, ctor_surface in decl.ctors:
            ctor_core = resolve(env, ctor_surface, scope_params)
            ctor_ty = force_whnf(
                world, infer(env, ctx, ctor_core, "the type of constructor '%s'" % ctor)
            )
            if not isinstance(ctor_ty, VType):
                raise CheckError(
                    "the type of constructor '%s' of data type '%s' must be a type, but it has type %s"
                    % (ctor, name, show_value(world, ctor_ty, ctx))
                )

            arg_names = []
            arg_type_cores = []
            arg_type_values = []
            current_core = ctor_core
            current_value = eval_term(world, ctx.env(), ctor_core)
            arg_ctx = ctx
            arg_index = 0
            while isinstance(current_core, TPi):
                current_value = force_whnf(world, current_value)
                if not isinstance(current_value, VPi):
                    raise InternalError("constructor type changed shape while being peeled")
                position = arg_index + 1
                label = (
                    "argument '%s'" % current_core.name
                    if current_core.name != "_"
                    else "argument %d" % position
                )
                dom_ty = force_whnf(
                    world,
                    infer(env, arg_ctx, current_core.dom, "the type of %s" % label),
                )
                if not isinstance(dom_ty, VType):
                    raise CheckError(
                        "the type of %s of constructor '%s' must be a type, but it has type %s"
                        % (label, ctor, show_value(world, dom_ty, arg_ctx))
                    )
                if dom_ty.level != 0:
                    raise CheckError(
                        "the type of %s of constructor '%s' lives in Type %d, but every constructor argument must be a type in Type 0"
                        % (label, ctor, dom_ty.level)
                    )
                arg_names.append(current_core.name)
                arg_type_cores.append(current_core.dom)
                arg_type_values.append(current_value.dom)
                arg_ctx = arg_ctx.bind(current_core.name, current_value.dom)
                fresh = VNeutral(HVar(ctx.depth + arg_index), ())
                current_value = apply_closure(world, current_value.cod, fresh)
                current_core = current_core.cod
                arg_index += 1
            result_value = force_whnf(world, current_value)

            expected_display = name
            if param_names:
                expected_display = "%s %s" % (name, " ".join(param_names))
            if not isinstance(result_value, VData) or result_value.name != name:
                raise CheckError(
                    "the type of constructor '%s' must end in '%s', but it ends in %s"
                    % (ctor, expected_display, show_value(world, result_value, ctx))
                )
            if len(result_value.params) != len(param_names) or not all(
                conv(world, result_value.params[i], param_neutrals[i]) for i in range(len(param_names))
            ):
                raise CheckError(
                    "the type of constructor '%s' must end in '%s', but it ends in %s"
                    % (ctor, expected_display, show_value(world, result_value, ctx))
                )

            flags = []
            for position, (arg_name, dom_value) in enumerate(zip(arg_names, arg_type_values)):
                label = "argument '%s'" % arg_name if arg_name != "_" else "argument %d" % (position + 1)
                scrutinee = force_whnf(world, dom_value)
                if isinstance(scrutinee, VData) and scrutinee.name == name:
                    if len(scrutinee.params) == len(param_names) and all(
                        conv(world, scrutinee.params[i], param_neutrals[i])
                        for i in range(len(param_names))
                    ):
                        flags.append(True)
                        continue
                    raise CheckError(
                        "recursive %s of constructor '%s' must be '%s' applied to the data parameters exactly"
                        % (label, ctor, name)
                    )
                if _mentions_data(world, dom_value, name):
                    raise CheckError(
                        "data type '%s' occurs in the type of %s of constructor '%s' in a position we do not support; only direct recursive arguments of type '%s ...' are allowed"
                        % (name, label, ctor, name)
                    )
                flags.append(False)

            nparams = len(param_names)
            ctor_type_core = ctor_core
            for param, core in reversed(list(zip(param_names, param_type_cores))):
                ctor_type_core = TPi(param, core, ctor_type_core)
            ctor_type_value = eval_term(world, (), ctor_type_core)
            entry = CtorEntry(
                name=ctor,
                data=name,
                nparams=nparams,
                nargs=len(arg_names),
                flags=tuple(flags),
                type_core=ctor_type_core,
                type_value=ctor_type_value,
            )
            env.entries[ctor] = entry
            world.add_ctor(CtorMeta(ctor, name, nparams, len(arg_names)))
            ctor_shapes.append((ctor, arg_names, arg_type_cores, flags))

        # Generate the eliminator type in surface syntax and type check it.
        used = set(env.entries)
        new_param_names = []
        for param in param_names:
            chosen = _fresh_name(param, used)
            used.add(chosen)
            new_param_names.append(chosen)

        def take(base):
            chosen = _fresh_name(base, used)
            used.add(chosen)
            return chosen

        p_name = take("P")
        method_names = [take("%s_case" % ctor) for ctor, *_ in ctor_shapes]
        target_name = take("target")
        param_type_surfaces = [
            to_surface(core, scope=tuple(new_param_names[:j]), avoid=avoid)
            for j, core in enumerate(param_type_cores)
        ]
        data_surface = _apply_surface(SName(name), [SName(p) for p in new_param_names])

        method_surfaces = []
        for (ctor, arg_names, arg_type_cores, flags), method_name in zip(ctor_shapes, method_names):
            surface_args = [take(arg_name) for arg_name in arg_names]
            ih_names = []
            for position, flag in enumerate(flags):
                if flag:
                    ih_names.append((position, take("ih_%s" % (arg_names[position] or "arg"))))
            ctor_term = _apply_surface(
                SName(ctor),
                [SName(p) for p in new_param_names] + [SName(a) for a in surface_args],
            )
            method = SApp(SName(p_name), ctor_term)
            ih_by_position = dict(ih_names)
            for position in range(len(arg_names) - 1, -1, -1):
                if position in ih_by_position:
                    method = SPi(
                        ih_by_position[position],
                        SApp(SName(p_name), SName(surface_args[position])),
                        method,
                    )
                dom_surface = to_surface(
                    arg_type_cores[position],
                    scope=tuple(new_param_names) + tuple(surface_args[:position]),
                    avoid=avoid,
                )
                method = SPi(surface_args[position], dom_surface, method)
            method_surfaces.append(method)

        body = SPi(target_name, data_surface, SApp(SName(p_name), SName(target_name)))
        for method_name, method_surface in reversed(list(zip(method_names, method_surfaces))):
            body = SPi(method_name, method_surface, body)
        body = SPi(p_name, SPi("_", data_surface, SType(0)), body)
        for param_name, param_type_surface in reversed(list(zip(new_param_names, param_type_surfaces))):
            body = SPi(param_name, param_type_surface, body)

        elim_type_core = resolve(env, body, ())
        elim_kind = force_whnf(
            world,
            infer(env, Context(), elim_type_core, "the type of the eliminator of '%s'" % name),
        )
        if not isinstance(elim_kind, VType):
            raise CheckError(
                "the generated eliminator type for '%s' is not a type" % name
            )
        elim_type_value = eval_term(world, (), elim_type_core)
        env.entries[elim_name] = ElimEntry(
            name=elim_name,
            data=name,
            nparams=len(param_names),
            ctor_names=tuple(ctor_names),
            type_core=elim_type_core,
            type_value=elim_type_value,
        )
        meta_flags = tuple(
            tuple(flags) for _ctor, _arg_names, _arg_types, flags in ctor_shapes
        )
        world.add_elim(
            ElimMeta(
                name=elim_name,
                data=name,
                nparams=len(param_names),
                ctor_names=tuple(ctor_names),
                flags=meta_flags,
            )
        )
        env.order.append(("data", name))
    except Exception:
        # A rejected declaration must not leave half-registered names behind.
        env.entries.clear()
        env.entries.update(saved_entries)
        world.datas.clear()
        world.datas.update(saved_datas)
        world.ctors.clear()
        world.ctors.update(saved_ctors)
        world.elims.clear()
        world.elims.update(saved_elims)
        raise


def add_def(env: Environment, decl: DefDecl) -> None:
    world = env.world
    name = decl.name
    if env.has(name):
        raise CheckError("the name '%s' is already declared" % name)

    type_core = resolve(env, decl.type, ())
    type_ty = force_whnf(
        world, infer(env, Context(), type_core, "the type of definition '%s'" % name)
    )
    if not isinstance(type_ty, VType):
        raise CheckError(
            "the type of definition '%s' must be a type, but it has type %s"
            % (name, show_value(world, type_ty))
        )
    type_value = eval_term(world, (), type_core)

    body_core = resolve(env, decl.body, ())
    check(env, Context(), body_core, type_value, "the body of definition '%s'" % name)
    body_value = eval_term(world, (), body_core)

    env.entries[name] = DefEntry(
        name=name,
        type_core=type_core,
        type_value=type_value,
        body_core=body_core,
        body_value=body_value,
    )
    world.add_def(name, body_value)
    env.order.append(("def", name))


def check_program(program: Program, env: Optional[Environment] = None) -> Environment:
    """Check every declaration in order, returning the resulting environment."""
    env = env if env is not None else Environment()
    for decl in program.decls:
        try:
            if isinstance(decl, DataDecl):
                add_data(env, decl)
            else:
                add_def(env, decl)
        except CheckError as error:
            if error.where is None:
                kind = "data" if isinstance(decl, DataDecl) else "definition"
                error.where = "%s '%s'" % (kind, decl.name)
            raise
    return env


def check_source(text, source="<text>", env: Optional[Environment] = None) -> Environment:
    """Parse and check a program; raises ParseError or CheckError."""
    program = parse_program(text, source)
    return check_program(program, env)


def check_term(env: Environment, text, source="<term>"):
    """Parse, resolve and infer a closed term; returns (core term, type value)."""
    surface = parse_expression(text, source)
    core = resolve(env, surface, ())
    ty = force_whnf(env.world, infer(env, Context(), core, "the term"))
    return core, ty
