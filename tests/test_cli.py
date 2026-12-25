"""Tests for the pistis command line interface."""

import io
import os
import sys
import tempfile
import unittest
from unittest import mock

from pistis import __version__, cli, demo
from pistis.errors import CheckError, InternalError
from tests.support import example_path, example_text, run_cli

NAT_FILE = example_path("nat.pst")


class HelpAndVersionTests(unittest.TestCase):
    def test_version_command(self):
        code, out, err = run_cli(["version"])
        self.assertEqual(code, 0)
        self.assertEqual(out, "pistis %s\n" % __version__)
        self.assertEqual(err, "")

    def test_version_flag(self):
        code, out, err = run_cli(["--version"])
        self.assertEqual(code, 0)
        self.assertEqual(out, "pistis %s\n" % __version__)
        self.assertEqual(err, "")

    def test_help_flag(self):
        code, out, err = run_cli(["--help"])
        self.assertEqual(code, 0)
        self.assertEqual(err, "")
        self.assertIn("usage: pistis", out)
        for command in ("check", "show", "eval", "demo", "version"):
            self.assertIn(command, out)

    def test_subcommand_help(self):
        for command in ("check", "show", "eval", "demo", "version"):
            with self.subTest(command=command):
                code, out, err = run_cli([command, "--help"])
                self.assertEqual(code, 0)
                self.assertEqual(err, "")
                self.assertIn("usage: pistis " + command, out)

    def test_constants(self):
        self.assertEqual(cli.EXIT_OK, 0)
        self.assertEqual(cli.EXIT_REJECTED, 1)
        self.assertEqual(cli.EXIT_INTERNAL, 2)
        self.assertEqual(cli.EXIT_USAGE, 3)
        self.assertEqual(cli.COMMANDS, ("check", "show", "eval", "demo", "version"))

    def test_version_matches_package(self):
        self.assertEqual(cli.__version__, __version__)


class UsageErrorTests(unittest.TestCase):
    def test_no_command(self):
        code, out, err = run_cli([])
        self.assertEqual(code, 3)
        self.assertEqual(out, "")
        self.assertEqual(
            err,
            "pistis: no command given; try 'pistis --help' "
            "(commands: check, show, eval, demo, version)\n",
        )

    def test_unknown_command(self):
        code, out, err = run_cli(["frobnicate"])
        self.assertEqual(code, 3)
        self.assertEqual(out, "")
        self.assertTrue(err.startswith("pistis: "))
        self.assertIn("invalid choice", err)
        self.assertIn("frobnicate", err)

    def test_unknown_option(self):
        code, out, err = run_cli(["check", "--bogus", NAT_FILE])
        self.assertEqual(code, 3)
        self.assertEqual(out, "")
        self.assertTrue(err.startswith("pistis: "))
        self.assertIn("unrecognized arguments", err)

    def test_check_needs_a_file(self):
        code, out, err = run_cli(["check"])
        self.assertEqual(code, 3)
        self.assertTrue(err.startswith("pistis: "))
        self.assertIn("FILE", err)

    def test_extra_argument_is_rejected(self):
        code, out, err = run_cli(["check", NAT_FILE, "extra"])
        self.assertEqual(code, 3)
        self.assertIn("unrecognized arguments", err)

    def test_eval_without_name_or_term(self):
        code, out, err = run_cli(["eval", NAT_FILE])
        self.assertEqual(code, 3)
        self.assertEqual(out, "")
        self.assertEqual(err, "pistis: eval needs exactly one of NAME or --term\n")

    def test_eval_with_both_name_and_term(self):
        code, out, err = run_cli(["eval", NAT_FILE, "plus", "--term", "zero"])
        self.assertEqual(code, 3)
        self.assertEqual(err, "pistis: eval needs exactly one of NAME or --term\n")

    def test_eval_unknown_definition(self):
        code, out, err = run_cli(["eval", NAT_FILE, "nope"])
        self.assertEqual(code, 3)
        self.assertEqual(err, "pistis: no definition named 'nope' in %s\n" % NAT_FILE)

    def test_eval_only_accepts_definitions(self):
        for name in ("Nat", "zero", "nat_elim"):
            with self.subTest(name=name):
                code, out, err = run_cli(["eval", NAT_FILE, name])
                self.assertEqual(code, 3)
                self.assertEqual(err, "pistis: no definition named '%s' in %s\n" % (name, NAT_FILE))

    def test_missing_file(self):
        missing = os.path.join(os.path.dirname(NAT_FILE), "no-such-file.pst")
        code, out, err = run_cli(["check", missing])
        self.assertEqual(code, 3)
        self.assertEqual(out, "")
        self.assertTrue(err.startswith("pistis: cannot read "))
        self.assertIn("no-such-file.pst", err)

    def test_directory_as_file(self):
        code, out, err = run_cli(["check", os.path.dirname(NAT_FILE)])
        self.assertEqual(code, 3)
        self.assertIn("cannot read ", err)

    def test_non_utf8_file(self):
        handle = tempfile.NamedTemporaryFile(delete=False, suffix=".pst")
        try:
            handle.write(b"\xff\xfe\x00bad")
            handle.close()
            code, out, err = run_cli(["check", handle.name])
            self.assertEqual(code, 3)
            self.assertEqual(err, "pistis: cannot read %s: not UTF-8 text\n" % handle.name)
        finally:
            os.unlink(handle.name)

    def test_broken_standard_input(self):
        class Broken:
            def read(self):
                raise OSError("no pipe")

        with mock.patch.object(sys, "stdin", Broken()):
            code, out, err = run_cli(["check", "-"])
        self.assertEqual(code, 3)
        self.assertEqual(err, "pistis: cannot read standard input: no pipe\n")


class CheckCommandTests(unittest.TestCase):
    def test_check_nat_example(self):
        code, out, err = run_cli(["check", NAT_FILE])
        self.assertEqual(code, 0)
        self.assertEqual(err, "")
        self.assertEqual(out, "%s: 9 declarations checked (12 symbols)\n" % NAT_FILE)

    def test_check_bool_example(self):
        path = example_path("bool.pst")
        code, out, err = run_cli(["check", path])
        self.assertEqual(code, 0)
        self.assertEqual(out, "%s: 5 declarations checked (8 symbols)\n" % path)

    def test_check_list_example(self):
        path = example_path("list.pst")
        code, out, err = run_cli(["check", path])
        self.assertEqual(code, 0)
        self.assertEqual(out, "%s: 5 declarations checked (8 symbols)\n" % path)

    def test_check_logic_example(self):
        path = example_path("logic.pst")
        code, out, err = run_cli(["check", path])
        self.assertEqual(code, 0)
        self.assertEqual(out, "%s: 8 declarations checked (11 symbols)\n" % path)

    def test_check_standard_input(self):
        code, out, err = run_cli(["check", "-"], stdin=example_text("nat.pst"))
        self.assertEqual(code, 0)
        self.assertEqual(err, "")
        self.assertEqual(out, "<stdin>: 9 declarations checked (12 symbols)\n")

    def test_check_empty_standard_input(self):
        code, out, err = run_cli(["check", "-"], stdin="")
        self.assertEqual(code, 0)
        self.assertEqual(out, "<stdin>: 0 declarations checked (0 symbols)\n")

    def test_check_type_error(self):
        path = example_path("bad", "mismatch.pst")
        code, out, err = run_cli(["check", path])
        self.assertEqual(code, 1)
        self.assertEqual(out, "")
        self.assertEqual(
            err,
            "pistis: %s: definition 'bad': the body of definition 'bad' has type "
            "Eq Nat zero zero, which is not Eq Nat zero (suc zero)\n" % path,
        )

    def test_check_positivity_error(self):
        path = example_path("bad", "negative.pst")
        code, out, err = run_cli(["check", path])
        self.assertEqual(code, 1)
        self.assertEqual(out, "")
        self.assertTrue(err.startswith("pistis: %s: data 'Bad': " % path))
        self.assertIn("only direct recursive arguments", err)

    def test_check_parse_error(self):
        path = example_path("bad", "syntax.pst")
        code, out, err = run_cli(["check", path])
        self.assertEqual(code, 1)
        self.assertEqual(out, "")
        self.assertEqual(
            err,
            "pistis: %s:4:11: expected an expression, but found ':='\n" % path,
        )

    def test_parse_error_from_standard_input(self):
        code, out, err = run_cli(["check", "-"], stdin="def x : :=")
        self.assertEqual(code, 1)
        self.assertEqual(
            err,
            "pistis: <stdin>:1:9: expected an expression, but found ':='\n",
        )


class ShowCommandTests(unittest.TestCase):
    def test_show_nat(self):
        code, out, err = run_cli(["show", NAT_FILE])
        self.assertEqual(code, 0)
        self.assertEqual(err, "")
        lines = out.splitlines()
        self.assertEqual(lines[0], "data Nat : Type 0")
        self.assertEqual(lines[1], "  zero : Nat")
        self.assertEqual(lines[2], "  suc : Nat -> Nat")
        self.assertTrue(lines[3].startswith("  nat_elim : (P : Nat -> Type 0) -> P zero -> "))
        self.assertEqual(lines[-1], "def plus_assoc : (a : Nat) -> (b : Nat) -> (c : Nat) -> "
                                    "Eq Nat (plus (plus a b) c) (plus a (plus b c))")
        self.assertIn("def plus : Nat -> Nat -> Nat", lines)

    def test_show_void(self):
        code, out, err = run_cli(["show", "-"], stdin="data Void : Type 0 where\n")
        self.assertEqual(code, 0)
        self.assertEqual(
            out,
            "data Void : Type 0\n"
            "  void_elim : (P : Void -> Type 0) -> (target : Void) -> P target\n",
        )

    def test_show_reports_errors_like_check(self):
        path = example_path("bad", "mismatch.pst")
        code, out, err = run_cli(["show", path])
        self.assertEqual(code, 1)
        self.assertEqual(out, "")
        self.assertIn("definition 'bad'", err)


class EvalCommandTests(unittest.TestCase):
    def test_eval_definition(self):
        code, out, err = run_cli(["eval", NAT_FILE, "plus"])
        self.assertEqual(code, 0)
        self.assertEqual(err, "")
        self.assertEqual(
            out,
            "plus\n"
            "  type        Nat -> Nat -> Nat\n"
            "  normal form fun n m => nat_elim (fun _ => Nat) m (fun k ih => suc ih) n\n",
        )

    def test_eval_proof_term_normal_form(self):
        code, out, err = run_cli(["eval", NAT_FILE, "eq_sym"])
        self.assertEqual(code, 0)
        self.assertEqual(
            out,
            "eq_sym\n"
            "  type        (A : Type 0) -> (x : A) -> (y : A) -> Eq A x y -> Eq A y x\n"
            "  normal form fun A x y p => J A (fun a b _ => Eq A b a) "
            "(fun a => refl A a) x y p\n",
        )

    def test_eval_bool_definition(self):
        path = example_path("bool.pst")
        code, out, err = run_cli(["eval", path, "not"])
        self.assertEqual(code, 0)
        self.assertEqual(
            out,
            "not\n"
            "  type        Bool -> Bool\n"
            "  normal form fun b => bool_elim (fun _ => Bool) true false b\n",
        )

    def test_eval_term(self):
        code, out, err = run_cli(
            ["eval", NAT_FILE, "--term", "plus (suc (suc zero)) (suc (suc zero))"]
        )
        self.assertEqual(code, 0)
        self.assertEqual(err, "")
        self.assertEqual(
            out,
            "plus (suc (suc zero)) (suc (suc zero))\n"
            "  type        Nat\n"
            "  normal form suc (suc (suc (suc zero)))\n",
        )

    def test_eval_term_title_is_stripped(self):
        code, out, err = run_cli(["eval", NAT_FILE, "--term", "  zero  "])
        self.assertEqual(code, 0)
        self.assertEqual(out.splitlines()[0], "zero")

    def test_eval_term_type_is_not_unfolded_unnecessarily(self):
        env_code, out, _err = run_cli(["eval", NAT_FILE, "--term", "plus_zero"])
        self.assertEqual(env_code, 0)
        self.assertIn("type        (n : Nat) -> Eq Nat (plus n zero) n", out)

    def test_eval_proof_term_reduces_j_on_refl(self):
        code, out, err = run_cli(
            [
                "eval",
                NAT_FILE,
                "--term",
                "J Nat (fun a b _ => Eq Nat a b) (fun a => refl Nat a) zero zero (refl Nat zero)",
            ]
        )
        self.assertEqual(code, 0)
        self.assertIn("normal form refl Nat zero", out)

    def test_eval_term_with_unbound_name(self):
        code, out, err = run_cli(["eval", NAT_FILE, "--term", "true"])
        self.assertEqual(code, 1)
        self.assertEqual(out, "")
        self.assertEqual(err, "pistis: %s: unknown name 'true'\n" % NAT_FILE)

    def test_eval_term_with_type_error(self):
        code, out, err = run_cli(["eval", NAT_FILE, "--term", "zero zero"])
        self.assertEqual(code, 1)
        self.assertEqual(out, "")
        self.assertEqual(
            err,
            "pistis: %s: cannot apply a term of type Nat, because it is not a function type\n"
            % NAT_FILE,
        )

    def test_eval_term_with_parse_error(self):
        code, out, err = run_cli(["eval", NAT_FILE, "--term", "suc ("])
        self.assertEqual(code, 1)
        self.assertEqual(out, "")
        self.assertTrue(err.startswith("pistis: <term>:1:6: "), err)
        self.assertIn("expected an expression", err)

    def test_eval_requires_a_valid_file_first(self):
        code, out, err = run_cli(["eval", example_path("bad", "mismatch.pst"), "bad"])
        self.assertEqual(code, 1)
        self.assertIn("definition 'bad'", err)

    def test_eval_term_from_standard_input_file(self):
        code, out, err = run_cli(
            ["eval", "-", "--term", "plus (suc zero) (suc zero)"],
            stdin=example_text("nat.pst"),
        )
        self.assertEqual(code, 0)
        self.assertEqual(err, "")
        self.assertEqual(
            out,
            "plus (suc zero) (suc zero)\n"
            "  type        Nat\n"
            "  normal form suc (suc zero)\n",
        )


class DemoCommandTests(unittest.TestCase):
    def test_demo_exit_code_and_output(self):
        code, out, err = run_cli(["demo"])
        self.assertEqual(code, 0)
        self.assertEqual(err, "")
        self.assertTrue(out.startswith("pistis %s demo: checking 7 claims\n" % __version__))
        self.assertTrue(out.endswith("all 7 claims hold\n"))

    def test_demo_matches_library_output(self):
        code, out, _err = run_cli(["demo"])
        self.assertEqual(code, 0)
        stream = io.StringIO()
        import contextlib

        with contextlib.redirect_stdout(stream):
            demo.run_demo()
        self.assertEqual(out, stream.getvalue())


class InternalErrorAndPipeTests(unittest.TestCase):
    def test_internal_error_exit_code(self):
        with mock.patch.object(cli, "_cmd_check", side_effect=InternalError("boom")):
            code, out, err = run_cli(["check", NAT_FILE])
        self.assertEqual(code, 2)
        self.assertEqual(out, "")
        self.assertEqual(err, "pistis: internal error: boom\n")

    def test_check_error_without_a_file_argument(self):
        with mock.patch.object(cli, "_cmd_version", side_effect=CheckError("odd")):
            code, out, err = run_cli(["version"])
        self.assertEqual(code, 1)
        self.assertEqual(out, "")
        self.assertEqual(err, "pistis: odd\n")

    def test_broken_pipe_is_silent_success(self):
        with mock.patch.object(cli, "_cmd_version", side_effect=BrokenPipeError()):
            code, out, err = run_cli(["version"])
        self.assertEqual(code, 0)
        self.assertEqual(out, "")
        self.assertEqual(err, "")

    def test_parse_error_from_mocked_command(self):
        from pistis.errors import ParseError

        error = ParseError("bad input", 2, 3, "x.pst")
        with mock.patch.object(cli, "_cmd_demo", side_effect=error):
            code, out, err = run_cli(["demo"])
        self.assertEqual(code, 1)
        self.assertEqual(err, "pistis: x.pst:2:3: bad input\n")


class MainEntryTests(unittest.TestCase):
    def test_main_accepts_an_explicit_list(self):
        code, out, err = run_cli(["version"])
        self.assertEqual(code, cli.EXIT_OK)
        self.assertIn(__version__, out)

    def test_subcommand_dispatch_covers_every_command(self):
        for command in cli.COMMANDS:
            with self.subTest(command=command):
                if command == "check":
                    argv = ["check", NAT_FILE]
                elif command == "show":
                    argv = ["show", NAT_FILE]
                elif command == "eval":
                    argv = ["eval", NAT_FILE, "plus"]
                elif command == "demo":
                    argv = ["demo"]
                else:
                    argv = ["version"]
                code, out, err = run_cli(argv)
                self.assertEqual(code, 0, err)
                self.assertTrue(out)


if __name__ == "__main__":
    unittest.main()
