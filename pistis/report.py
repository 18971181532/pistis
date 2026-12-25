"""Text reports for the command line: summaries, signatures and evaluation."""

from __future__ import annotations

from .printer import format_term


def plural(count, singular, plural_form=None):
    if count == 1:
        return singular
    return plural_form if plural_form is not None else singular + "s"


def data_header(env, entry):
    """Render ``data List (A : Type 0) : Type 0`` for a data entry."""
    parts = ["data", entry.name]
    for position, param_name in enumerate(entry.param_names):
        param_type = format_term(
            entry.param_type_cores[position],
            context=tuple(reversed(entry.param_names[:position])),
        )
        parts.append("(%s : %s)" % (param_name, param_type))
    parts.append(": Type 0")
    return " ".join(parts)


def def_header(env, entry):
    return "def %s : %s" % (entry.name, format_term(entry.type_core))


def show_lines(env):
    """Signatures of every user declaration, with the generated helpers."""
    lines = []
    for kind, name in env.order:
        entry = env.entries[name]
        if kind == "data":
            lines.append(data_header(env, entry))
            for ctor in entry.ctor_names:
                lines.append("  %s : %s" % (ctor, format_term(env.entries[ctor].type_core)))
            elim = env.entries[entry.elim_name]
            lines.append("  %s : %s" % (elim.name, format_term(elim.type_core)))
        else:
            lines.append(def_header(env, entry))
    return lines


def check_summary(env, source):
    declarations = len(env.order)
    symbols = len(env.entries)
    return "%s: %d %s checked (%d %s)" % (
        source,
        declarations,
        plural(declarations, "declaration"),
        symbols,
        plural(symbols, "symbol"),
    )


def eval_lines(title, type_text, normal_text):
    return [
        title,
        "  type        %s" % type_text,
        "  normal form %s" % normal_text,
    ]
