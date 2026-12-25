"""The pistis command line: check, show, eval, demo, version."""

import argparse
import sys

from . import __version__, demo, report
from .errors import CheckError, InternalError, ParseError, UsageError
from .kernel import DefEntry, check_source, check_term
from .nbe import eval_term, readback
from .printer import format_term

EXIT_OK = 0
EXIT_REJECTED = 1
EXIT_INTERNAL = 2
EXIT_USAGE = 3

COMMANDS = ("check", "show", "eval", "demo", "version")


class _Parser(argparse.ArgumentParser):
    def error(self, message):
        raise UsageError(message)


def _build_parser():
    parser = _Parser(
        prog="pistis",
        description=(
            "A small dependently typed proof assistant: check definitions and proofs, "
            "show signatures, and evaluate terms in a verified environment."
        ),
    )
    parser.add_argument("--version", action="version", version="pistis %s" % __version__)
    sub = parser.add_subparsers(dest="command", metavar="command")

    check_parser = sub.add_parser(
        "check",
        help="parse and type check a program",
        description="Check every declaration in a pistis source file.",
    )
    check_parser.add_argument("file", metavar="FILE", help="source file, or - for stdin")

    show_parser = sub.add_parser(
        "show",
        help="print the signatures a program introduces",
        description="Check a file, then print its data types, constructors, eliminators and definitions.",
    )
    show_parser.add_argument("file", metavar="FILE", help="source file, or - for stdin")

    eval_parser = sub.add_parser(
        "eval",
        help="normalize a definition or a term",
        description="Check a file, then evaluate a definition name or a --term expression to normal form.",
    )
    eval_parser.add_argument("file", metavar="FILE", help="source file, or - for stdin")
    eval_parser.add_argument(
        "name", metavar="NAME", nargs="?", default=None, help="a definition from the file"
    )
    eval_parser.add_argument(
        "--term", metavar="TERM", default=None, help="a closed term to evaluate in the file's environment"
    )

    sub.add_parser(
        "demo",
        help="run the seven self-checking claims",
        description="Check seven claims about the kernel while it runs.",
    )
    sub.add_parser(
        "version",
        help="print the version",
        description="Print the pistis version.",
    )
    return parser


def _label(path):
    return "<stdin>" if path == "-" else path


def _read_text(path):
    if path == "-":
        try:
            return sys.stdin.read()
        except OSError as exc:
            raise UsageError("cannot read standard input: %s" % exc) from None
    label = _label(path)
    try:
        with open(path, "r", encoding="utf-8") as handle:
            return handle.read()
    except OSError as exc:
        reason = exc.strerror or str(exc)
        raise UsageError("cannot read %s: %s" % (label, reason)) from None
    except UnicodeDecodeError:
        raise UsageError("cannot read %s: not UTF-8 text" % label) from None


def _load(path):
    source = _label(path)
    return source, check_source(_read_text(path), source)


def _cmd_check(args):
    source, env = _load(args.file)
    print(report.check_summary(env, source))
    return EXIT_OK


def _cmd_show(args):
    _source, env = _load(args.file)
    for line in report.show_lines(env):
        print(line)
    return EXIT_OK


def _cmd_eval(args):
    if (args.name is None) == (args.term is None):
        raise UsageError("eval needs exactly one of NAME or --term")
    source, env = _load(args.file)
    if args.name is not None:
        entry = env.get(args.name)
        if not isinstance(entry, DefEntry):
            raise UsageError("no definition named '%s' in %s" % (args.name, source))
        type_text = format_term(entry.type_core)
        normal_text = format_term(readback(env.world, entry.body_value, 0, unfold=True))
        title = args.name
    else:
        core, ty = check_term(env, args.term)
        type_text = format_term(readback(env.world, ty, 0))
        value = eval_term(env.world, (), core)
        normal_text = format_term(readback(env.world, value, 0, unfold=True))
        title = args.term.strip()
    for line in report.eval_lines(title, type_text, normal_text):
        print(line)
    return EXIT_OK


def _cmd_demo(args):
    demo.run_demo()
    return EXIT_OK


def _cmd_version(args):
    print("pistis %s" % __version__)
    return EXIT_OK


def main(argv=None):
    parser = _build_parser()
    args = None
    try:
        try:
            args = parser.parse_args(argv)
        except SystemExit as exc:
            return EXIT_OK if exc.code in (0, None) else EXIT_USAGE
        if args.command is None:
            raise UsageError(
                "no command given; try 'pistis --help' (commands: %s)" % ", ".join(COMMANDS)
            )
        if args.command == "check":
            return _cmd_check(args)
        if args.command == "show":
            return _cmd_show(args)
        if args.command == "eval":
            return _cmd_eval(args)
        if args.command == "demo":
            return _cmd_demo(args)
        if args.command == "version":
            return _cmd_version(args)
        raise UsageError("unknown command '%s'" % args.command)
    except BrokenPipeError:
        return EXIT_OK
    except UsageError as exc:
        print("pistis: %s" % exc.message, file=sys.stderr)
        return EXIT_USAGE
    except ParseError as exc:
        print("pistis: %s" % exc, file=sys.stderr)
        return EXIT_REJECTED
    except CheckError as exc:
        prefix = ""
        if args is not None and getattr(args, "file", None) is not None:
            prefix = "%s: " % _label(args.file)
        print("pistis: %s%s" % (prefix, str(exc)), file=sys.stderr)
        return EXIT_REJECTED
    except InternalError as exc:
        print("pistis: internal error: %s" % exc.message, file=sys.stderr)
        return EXIT_INTERNAL
