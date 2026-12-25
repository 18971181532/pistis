"""Tests for packaging metadata, project layout and module hygiene."""

import ast
import os
import re
import sys
import unittest

import pistis
from tests.support import ROOT, example_path

PACKAGE = os.path.join(ROOT, "pistis")

EXPECTED_MODULES = {
    "__init__.py",
    "__main__.py",
    "cli.py",
    "demo.py",
    "errors.py",
    "kernel.py",
    "nbe.py",
    "parser.py",
    "printer.py",
    "report.py",
    "syntax.py",
}

# Relative imports each module is allowed to make.  The kernel is at the top
# of the dependency order; the semantic and syntactic layers know nothing of it.
ALLOWED_IMPORTS = {
    "__init__": set(),
    "errors": set(),
    "syntax": set(),
    "parser": {"errors", "syntax"},
    "printer": {"syntax"},
    "nbe": {"errors", "syntax"},
    "kernel": {"errors", "nbe", "parser", "printer", "syntax"},
    "report": {"printer"},
    "demo": {"__init__", "errors", "kernel", "nbe", "printer"},
    "cli": {"__init__", "demo", "errors", "kernel", "nbe", "printer", "report"},
    "__main__": {"cli"},
}


def read(relative):
    with open(os.path.join(ROOT, relative), "r", encoding="utf-8") as handle:
        return handle.read()


def imports_of(path):
    with open(path, "r", encoding="utf-8") as handle:
        tree = ast.parse(handle.read(), filename=path)
    relative = set()
    external = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                external.add(alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom):
            if node.level > 0:
                if node.module:
                    relative.add(node.module.split(".")[0])
                else:
                    relative.add("__init__")
                    for alias in node.names:
                        if alias.name + ".py" in EXPECTED_MODULES:
                            relative.add(alias.name)
            else:
                external.add((node.module or "").split(".")[0])
    return relative, external


class VersionTests(unittest.TestCase):
    def test_version_string(self):
        self.assertEqual(pistis.__version__, "1.0.0")

    def test_pyproject_agrees_with_package_version(self):
        text = read("pyproject.toml")
        found = re.search(r'^version = "([^"]+)"', text, re.MULTILINE)
        self.assertIsNotNone(found)
        self.assertEqual(found.group(1), pistis.__version__)

    def test_pyproject_metadata(self):
        text = read("pyproject.toml")
        self.assertIn('name = "pistis-tt"', text)
        self.assertIn('requires-python = ">=3.10"', text)
        self.assertIn('license = "MIT"', text)
        self.assertIn('license-files = ["LICENSE"]', text)
        self.assertIn('readme = "README.md"', text)
        self.assertIn('[build-system]', text)
        self.assertIn('build-backend = "setuptools.build_meta"', text)

    def test_console_script_entry_point(self):
        text = read("pyproject.toml")
        self.assertIn("[project.scripts]", text)
        self.assertIn('pistis = "pistis.cli:main"', text)

    def test_package_listing(self):
        text = read("pyproject.toml")
        self.assertIn('[tool.setuptools]', text)
        self.assertIn('packages = ["pistis"]', text)

    def test_keywords_and_classifiers(self):
        text = read("pyproject.toml")
        for keyword in ("dependent-types", "proof-assistant", "normalization-by-evaluation"):
            self.assertIn('"%s"' % keyword, text)
        self.assertIn("Programming Language :: Python :: 3.10", text)
        self.assertIn("Programming Language :: Python :: 3.13", text)


class LayeringTests(unittest.TestCase):
    def test_exact_module_set(self):
        found = {name for name in os.listdir(PACKAGE) if name.endswith(".py")}
        self.assertEqual(found, EXPECTED_MODULES)

    def test_every_module_has_a_docstring(self):
        for name in sorted(EXPECTED_MODULES):
            with self.subTest(module=name):
                tree = ast.parse(read(os.path.join("pistis", name)))
                docstring = ast.get_docstring(tree)
                self.assertIsNotNone(docstring)
                self.assertGreater(len(docstring), 20)

    def test_no_third_party_imports(self):
        allowed = set(sys.stdlib_module_names)
        for name in sorted(EXPECTED_MODULES):
            path = os.path.join(PACKAGE, name)
            relative, external = imports_of(path)
            for module in external:
                self.assertIn(module, allowed, "%s imports non-stdlib %r" % (name, module))

    def test_relative_imports_follow_the_layering(self):
        for name in sorted(EXPECTED_MODULES):
            stem = name[:-3]
            path = os.path.join(PACKAGE, name)
            relative, _external = imports_of(path)
            self.assertEqual(
                relative,
                ALLOWED_IMPORTS[stem],
                "%s imports %r, allowed %r" % (stem, sorted(relative), sorted(ALLOWED_IMPORTS[stem])),
            )

    def test_lower_layers_do_not_import_the_kernel(self):
        for stem in ("errors", "syntax", "parser", "printer", "nbe", "report"):
            relative, _external = imports_of(os.path.join(PACKAGE, stem + ".py"))
            self.assertNotIn("kernel", relative, stem)
            self.assertNotIn("cli", relative, stem)
            self.assertNotIn("demo", relative, stem)

    def test_importing_the_package_is_cheap(self):
        # __init__ only exposes the version, so importing pistis does not pull
        # in the kernel or the parser.
        code = (
            "import pistis, sys; "
            "print('pistis.kernel' in sys.modules, pistis.__version__)"
        )
        import subprocess

        result = subprocess.run(
            [sys.executable, "-c", code],
            cwd=ROOT,
            capture_output=True,
            text=True,
            encoding="utf-8",
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), "False 1.0.0")

    def test_main_module_calls_main(self):
        source = read("pistis/__main__.py")
        self.assertIn("from .cli import main", source)
        self.assertIn("sys.exit(main())", source)

    def test_parser_does_not_use_eval_or_exec(self):
        tree = ast.parse(read("pistis/parser.py"))
        for node in ast.walk(tree):
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                self.assertNotIn(node.func.id, ("eval", "exec", "compile"))

    def test_cli_does_not_load_user_code(self):
        tree = ast.parse(read("pistis/cli.py"))
        names = {
            node.id
            for node in ast.walk(tree)
            if isinstance(node, ast.Name)
        }
        for forbidden in ("eval", "exec", "compile", "__import__", "open_module"):
            self.assertNotIn(forbidden, names)


class DocumentationTests(unittest.TestCase):
    def test_readme_exists_with_required_sections(self):
        text = read("README.md")
        self.assertGreater(len(text), 3000)
        for heading in (
            "# pistis",
            "## What it proves",
            "## Requirements and installation",
            "## Usage",
            "## The language",
            "## Exit codes",
            "## Command reference",
            "## The demo",
            "## Tests",
            "## Project layout",
            "## Design notes and limits",
            "## License",
        ):
            self.assertIn(heading, text, heading)

    def test_readme_documents_every_command(self):
        text = read("README.md")
        for command in ("check", "show", "eval", "demo", "version"):
            self.assertIn("pistis " + command, text)
        self.assertIn("pistis eval examples/nat.pst --term", text)
        self.assertIn("pip install", text)

    def test_readme_has_ci_badge(self):
        text = read("README.md")
        self.assertIn(
            "https://github.com/18971181532/pistis/actions/workflows/tests.yml/badge.svg",
            text,
        )

    def test_license(self):
        text = read("LICENSE")
        self.assertTrue(text.startswith("MIT License\n"))
        self.assertIn("Copyright (c) 2026 18971181532", text)
        self.assertIn("THE SOFTWARE IS PROVIDED \"AS IS\"", text)

    def test_workflow_matrix_and_steps(self):
        text = read(".github/workflows/tests.yml")
        for os_name in ("ubuntu-latest", "macos-latest", "windows-latest"):
            self.assertIn(os_name, text)
        for version in ("3.10", "3.11", "3.12", "3.13"):
            self.assertIn('"%s"' % version, text)
        self.assertIn("python run_tests.py", text)
        self.assertIn("python -m pistis demo", text)
        self.assertIn("python tools/smoke.py", text)
        self.assertIn("python -m pip install .", text)
        self.assertIn("pistis check examples/nat.pst", text)

    def test_git_attributes_and_ignore(self):
        attributes = read(".gitattributes")
        self.assertIn("* text=auto eol=lf", attributes)
        self.assertIn("*.pst text eol=lf", attributes)
        ignored = read(".gitignore")
        self.assertIn("__pycache__/", ignored)
        self.assertIn("*.egg-info/", ignored)

    def test_docs_svg_files(self):
        for name in ("pipeline.svg", "identities.svg"):
            with self.subTest(name=name):
                text = read(os.path.join("docs", name))
                self.assertTrue(text.lstrip().startswith("<svg"))
                self.assertIn("</svg>", text)
                self.assertIn('viewBox="0 0 960 560"', text)


class ProjectLayoutTests(unittest.TestCase):
    def test_examples_exist(self):
        for name in ("nat.pst", "bool.pst", "list.pst", "logic.pst"):
            with self.subTest(name=name):
                self.assertTrue(os.path.isfile(example_path(name)))
        for name in ("mismatch.pst", "negative.pst", "syntax.pst"):
            with self.subTest(name=name):
                self.assertTrue(os.path.isfile(example_path("bad", name)))

    def test_runner_and_smoke_exist(self):
        self.assertTrue(os.path.isfile(os.path.join(ROOT, "run_tests.py")))
        self.assertTrue(os.path.isfile(os.path.join(ROOT, "tools", "smoke.py")))

    def test_test_modules_exist(self):
        expected = {
            "__init__.py",
            "support.py",
            "test_cli.py",
            "test_demo.py",
            "test_errors.py",
            "test_kernel.py",
            "test_nbe.py",
            "test_package.py",
            "test_parser.py",
            "test_printer.py",
            "test_properties.py",
            "test_report.py",
            "test_syntax.py",
        }
        found = {name for name in os.listdir(os.path.join(ROOT, "tests")) if name.endswith(".py")}
        self.assertEqual(found, expected)

    def test_runner_discovers_everything(self):
        text = read("run_tests.py")
        self.assertIn("unittest.defaultTestLoader.discover", text)
        self.assertIn('top_level_dir="."', text)

    def test_all_python_files_compile(self):
        import py_compile

        paths = [
            os.path.join(PACKAGE, name) for name in sorted(EXPECTED_MODULES)
        ]
        paths.append(os.path.join(ROOT, "run_tests.py"))
        paths.append(os.path.join(ROOT, "tools", "smoke.py"))
        for path in paths:
            with self.subTest(path=os.path.basename(path)):
                py_compile.compile(path, doraise=True)


if __name__ == "__main__":
    unittest.main()
