"""Tests for the exception hierarchy in pistis.errors."""

import unittest

from pistis.errors import CheckError, InternalError, ParseError, PistisError, UsageError


class BaseErrorTests(unittest.TestCase):
    def test_message_is_stored(self):
        error = PistisError("something went wrong")
        self.assertEqual(error.message, "something went wrong")
        self.assertEqual(str(error), "something went wrong")

    def test_where_prefixes_the_message(self):
        error = PistisError("body does not match", where="definition 'bad'")
        self.assertEqual(str(error), "definition 'bad': body does not match")

    def test_where_defaults_to_none(self):
        self.assertIsNone(PistisError("x").where)

    def test_empty_where_is_not_printed(self):
        self.assertEqual(str(PistisError("x", where="")), "x")

    def test_is_an_exception(self):
        with self.assertRaises(PistisError):
            raise PistisError("boom")

    def test_args_contains_the_message(self):
        error = PistisError("boom")
        self.assertEqual(error.args, ("boom",))


class ParseErrorTests(unittest.TestCase):
    def test_location(self):
        error = ParseError("bad token", 3, 14, "demo.pst")
        self.assertEqual(error.location(), "demo.pst:3:14")

    def test_string_starts_with_location(self):
        error = ParseError("bad token", 3, 14, "demo.pst")
        self.assertEqual(str(error), "demo.pst:3:14: bad token")

    def test_default_source(self):
        error = ParseError("x", 1, 1)
        self.assertEqual(error.source, "<text>")
        self.assertTrue(str(error).startswith("<text>:1:1: "))

    def test_is_a_pistis_error(self):
        self.assertIsInstance(ParseError("x", 1, 1), PistisError)

    def test_line_and_column_are_kept(self):
        error = ParseError("x", 9, 2)
        self.assertEqual((error.line, error.column), (9, 2))

    def test_where_is_none(self):
        self.assertIsNone(ParseError("x", 1, 1).where)


class CheckErrorTests(unittest.TestCase):
    def test_plain_message(self):
        error = CheckError("types do not match")
        self.assertEqual(str(error), "types do not match")

    def test_with_where(self):
        error = CheckError("types do not match", where="data 'Nat'")
        self.assertEqual(str(error), "data 'Nat': types do not match")
        self.assertEqual(error.where, "data 'Nat'")

    def test_message_does_not_include_where(self):
        error = CheckError("types do not match", where="data 'Nat'")
        self.assertEqual(error.message, "types do not match")


class OtherErrorTests(unittest.TestCase):
    def test_usage_error(self):
        error = UsageError("unknown option")
        self.assertIsInstance(error, PistisError)
        self.assertEqual(str(error), "unknown option")

    def test_internal_error(self):
        error = InternalError("stuck")
        self.assertIsInstance(error, PistisError)
        self.assertEqual(str(error), "stuck")

    def test_classes_are_distinct(self):
        self.assertFalse(issubclass(CheckError, ParseError))
        self.assertFalse(issubclass(UsageError, CheckError))
        self.assertFalse(issubclass(InternalError, UsageError))


if __name__ == "__main__":
    unittest.main()
