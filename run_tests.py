#!/usr/bin/env python3
"""Run the whole suite with the standard library only."""

import sys
import unittest


def main():
    suite = unittest.defaultTestLoader.discover("tests", top_level_dir=".")
    verbosity = 2 if "-v" in sys.argv[1:] else 1
    result = unittest.TextTestRunner(verbosity=verbosity).run(suite)
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    sys.exit(main())
