"""Tests for the seven self-checking claims in pistis.demo."""

import contextlib
import io
import unittest

from pistis import __version__, demo
from pistis.errors import CheckError, InternalError
from tests.support import NAT_PLUS, env_of

EXPECTED_LINES = [
    "pistis %s demo: checking 7 claims" % __version__,
    "  [1/7] plus_comm checks: (n : Nat) -> (m : Nat) -> Eq Nat (plus n m) (plus m n)",
    "  [2/7] plus (suc (suc zero)) (suc (suc zero)) normalizes to suc (suc (suc (suc zero)))",
    "  [3/7] not (not true) normalizes to true, and not_not is proved",
    "  [4/7] append_assoc is proved for List",
    "  [5/7] a wrong proof is rejected (refl cannot prove zero = suc zero)",
    "  [6/7] a negative data type is rejected (positivity check)",
    "  [7/7] Type 0 lives in Type 1, not in Type 0 (the universe hierarchy)",
    "all 7 claims hold",
]


def capture_demo():
    stream = io.StringIO()
    with contextlib.redirect_stdout(stream):
        demo.run_demo()
    return stream.getvalue()


class DemoTests(unittest.TestCase):
    def test_demo_output(self):
        self.assertEqual(capture_demo(), "\n".join(EXPECTED_LINES) + "\n")

    def test_demo_is_deterministic(self):
        self.assertEqual(capture_demo(), capture_demo())

    def test_demo_reports_seven_numbered_claims(self):
        output = capture_demo()
        for index in range(1, 8):
            self.assertIn("[%d/7]" % index, output)
        self.assertEqual(output.count("[1/7]"), 1)
        self.assertEqual(output.count("[7/7]"), 1)

    def test_demo_checks_all_claims_on_every_run(self):
        # Running twice must not leak environment state between runs.
        self.assertEqual(capture_demo().count("all 7 claims hold"), 1)
        self.assertEqual(capture_demo().count("all 7 claims hold"), 1)

    def test_run_demo_returns_none(self):
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertIsNone(demo.run_demo())


class HelperTests(unittest.TestCase):
    def test_must_accepts_true(self):
        self.assertIsNone(demo._must(True, "never"))

    def test_must_rejects_false_with_internal_error(self):
        with self.assertRaises(InternalError) as caught:
            demo._must(False, "something broke")
        self.assertEqual(caught.exception.message, "demo claim failed: something broke")

    def test_normal_form_unfolds_definitions(self):
        env = env_of(NAT_PLUS)
        self.assertEqual(
            demo._normal_form(env, "plus (suc zero) (suc (suc zero))"),
            "suc (suc (suc zero))",
        )

    def test_normal_form_of_a_variable_free_term(self):
        env = env_of(NAT_PLUS)
        self.assertEqual(demo._normal_form(env, "zero"), "zero")

    def test_normal_form_propagates_check_errors(self):
        env = env_of(NAT_PLUS)
        with self.assertRaises(CheckError):
            demo._normal_form(env, "zero zero")

    def test_rejected_accepts_a_matching_rejection(self):
        self.assertIsNone(demo._rejected(demo.WRONG_PROOF, "which is not Eq Nat zero (suc zero)"))

    def test_rejected_fails_when_the_message_does_not_match(self):
        with self.assertRaises(InternalError) as caught:
            demo._rejected(demo.WRONG_PROOF, "some other wording")
        self.assertIn("did not mention", caught.exception.message)

    def test_rejected_fails_when_the_program_is_accepted(self):
        with self.assertRaises(InternalError) as caught:
            demo._rejected(demo.NAT_DEMO, "anything")
        self.assertIn("expected a rejection", caught.exception.message)

    def test_demo_fragments_are_self_contained(self):
        for name in ("NAT_DEMO", "BOOL_DEMO", "LIST_DEMO"):
            with self.subTest(snippet=name):
                text = getattr(demo, name)
                self.assertIn("data ", text)
                self.assertIn("def ", text)

    def test_wrong_proof_snippet_is_ill_typed(self):
        from pistis.kernel import check_source

        with self.assertRaises(CheckError):
            check_source(demo.WRONG_PROOF, "<test>")

    def test_negative_data_snippet_is_rejected(self):
        from pistis.kernel import check_source

        with self.assertRaises(CheckError):
            check_source(demo.NEGATIVE_DATA, "<test>")

    def test_universe_snippet_is_rejected(self):
        from pistis.kernel import check_source

        with self.assertRaises(CheckError):
            check_source(demo.UNIVERSE_PROOF, "<test>")

    def test_nat_demo_defines_plus_comm(self):
        from pistis.kernel import check_source

        env = check_source(demo.NAT_DEMO, "<test>")
        self.assertIn("plus_comm", env.entries)

    def test_bool_demo_defines_not_not(self):
        from pistis.kernel import check_source

        env = check_source(demo.BOOL_DEMO, "<test>")
        self.assertIn("not_not", env.entries)

    def test_list_demo_defines_append_assoc(self):
        from pistis.kernel import check_source

        env = check_source(demo.LIST_DEMO, "<test>")
        self.assertIn("append_assoc", env.entries)


if __name__ == "__main__":
    unittest.main()
