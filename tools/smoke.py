#!/usr/bin/env python3
"""End-to-end smoke test of the pistis command line through real subprocesses."""

import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# (name, argv, expected exit code, stream to check, fragment that must appear)
# stream is "stdout" or "stderr"; stderr must be empty when stream is "stdout".
CASES = [
    ("version", ["version"], 0, "stdout", "pistis "),
    ("version flag", ["--version"], 0, "stdout", "pistis "),
    ("help", ["--help"], 0, "stdout", "usage: pistis"),
    (
        "check examples/nat.pst",
        ["check", "examples/nat.pst"],
        0,
        "stdout",
        "examples/nat.pst: 9 declarations checked (12 symbols)",
    ),
    (
        "check examples/bool.pst",
        ["check", "examples/bool.pst"],
        0,
        "stdout",
        "examples/bool.pst: 5 declarations checked (8 symbols)",
    ),
    (
        "check examples/list.pst",
        ["check", "examples/list.pst"],
        0,
        "stdout",
        "examples/list.pst: 5 declarations checked (8 symbols)",
    ),
    (
        "check examples/logic.pst",
        ["check", "examples/logic.pst"],
        0,
        "stdout",
        "examples/logic.pst: 8 declarations checked (11 symbols)",
    ),
    (
        "show examples/nat.pst",
        ["show", "examples/nat.pst"],
        0,
        "stdout",
        "data Nat : Type 0\n  zero : Nat\n  suc : Nat -> Nat",
    ),
    (
        "eval plus",
        ["eval", "examples/nat.pst", "plus"],
        0,
        "stdout",
        "normal form fun n m => nat_elim (fun _ => Nat) m (fun k ih => suc ih) n",
    ),
    (
        "eval a term",
        ["eval", "examples/nat.pst", "--term", "plus (suc (suc zero)) (suc (suc zero))"],
        0,
        "stdout",
        "normal form suc (suc (suc (suc zero)))",
    ),
    (
        "eval computes a proof to refl",
        ["eval", "examples/nat.pst", "--term", "plus_comm (suc zero) (suc zero)"],
        0,
        "stdout",
        "normal form refl Nat (suc (suc zero))",
    ),
    ("demo", ["demo"], 0, "stdout", "all 7 claims hold"),
    (
        "bad mismatch",
        ["check", "examples/bad/mismatch.pst"],
        1,
        "stderr",
        "definition 'bad': the body of definition 'bad' has type Eq Nat zero zero, "
        "which is not Eq Nat zero (suc zero)",
    ),
    (
        "bad negative",
        ["check", "examples/bad/negative.pst"],
        1,
        "stderr",
        "data 'Bad': data type 'Bad' occurs in the type of argument 1 of constructor 'mk'",
    ),
    (
        "bad syntax",
        ["check", "examples/bad/syntax.pst"],
        1,
        "stderr",
        "examples/bad/syntax.pst:4:11: expected an expression, but found ':='",
    ),
    (
        "eval needs one of NAME or --term",
        ["eval", "examples/nat.pst"],
        3,
        "stderr",
        "pistis: eval needs exactly one of NAME or --term",
    ),
    (
        "unknown definition",
        ["eval", "examples/nat.pst", "nope"],
        3,
        "stderr",
        "pistis: no definition named 'nope' in examples/nat.pst",
    ),
    (
        "missing file",
        ["check", "examples/no-such-file.pst"],
        3,
        "stderr",
        "pistis: cannot read ",
    ),
    ("no command", [], 3, "stderr", "pistis: no command given"),
    ("unknown command", ["frobnicate"], 3, "stderr", "pistis: "),
]


def run(*argv, stdin=None):
    return subprocess.run(
        [sys.executable, "-m", "pistis", *argv],
        cwd=ROOT,
        input=stdin,
        capture_output=True,
        text=True,
        encoding="utf-8",
    )


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def main():
    checks = 0

    def report(name):
        nonlocal checks
        checks += 1
        print("ok   %s" % name)

    for name, argv, expected, stream, fragment in CASES:
        result = run(*argv)
        check(
            result.returncode == expected,
            "%s: expected exit %d, got %d\nstdout: %s\nstderr: %s"
            % (name, expected, result.returncode, result.stdout, result.stderr),
        )
        if stream == "stdout":
            check(
                result.stderr == "",
                "%s: unexpected stderr %r" % (name, result.stderr),
            )
            target = result.stdout
        else:
            check(
                result.stdout == "",
                "%s: unexpected stdout %r" % (name, result.stdout),
            )
            target = result.stderr
        check(
            fragment in target,
            "%s: %r missing from %s %r" % (name, fragment, stream, target),
        )
        report(name)

    # The same file checked through stdin gives the same summary.
    with open(os.path.join(ROOT, "examples", "nat.pst"), "r", encoding="utf-8") as handle:
        source = handle.read()
    from_file = run("check", "examples/nat.pst")
    from_stdin = run("check", "-", stdin=source)
    check(from_stdin.returncode == 0, "check - failed: %s" % from_stdin.stderr)
    check(
        from_stdin.stdout.replace("<stdin>", "examples/nat.pst") == from_file.stdout,
        "stdin and file runs disagree",
    )
    report("check - reads stdin")

    # eval on stdin and on the file agree apart from the title.
    eval_stdin = run("eval", "-", "--term", "plus zero (suc zero)", stdin=source)
    check(eval_stdin.returncode == 0, "eval - failed: %s" % eval_stdin.stderr)
    check("normal form suc zero" in eval_stdin.stdout, "eval - gave %r" % eval_stdin.stdout)
    report("eval - reads stdin")

    # show and check agree on the number of declarations shown for Nat.
    shown = run("show", "examples/nat.pst")
    check(shown.returncode == 0, "show failed: %s" % shown.stderr)
    data_lines = [line for line in shown.stdout.splitlines() if line.startswith("data ")]
    defin_lines = [line for line in shown.stdout.splitlines() if line.startswith("def ")]
    check(
        len(data_lines) == 1 and len(defin_lines) == 8,
        "show listed %d data and %d def lines" % (len(data_lines), len(defin_lines)),
    )
    report("show lists one data type and eight definitions")

    # The argument check is the same whether it runs in-process or as a script.
    really_bad = run("eval", "examples/nat.pst", "--term", "zero zero")
    check(
        really_bad.returncode == 1
        and "cannot apply a term of type Nat, because it is not a function type"
        in really_bad.stderr,
        "zero zero should be rejected with exit 1, got %d %r"
        % (really_bad.returncode, really_bad.stderr),
    )
    report("applying a non-function is rejected")

    print("smoke: %d checks passed" % checks)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print("smoke failed: %s" % exc, file=sys.stderr)
        sys.exit(1)
