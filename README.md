# pistis

[![tests](https://github.com/18971181532/pistis/actions/workflows/tests.yml/badge.svg)](https://github.com/18971181532/pistis/actions/workflows/tests.yml)

**A small dependently typed proof assistant — you write data types, definitions and proofs in a tiny language; a bidirectional kernel checks them and normalization by evaluation computes with them.**

`pistis` is a self-contained implementation of a dependently typed core: universes `Type l`, dependent functions with beta and eta, parameterised first-order inductive data types with automatically generated eliminators, the identity type `Eq` with `refl` and `J`, and transparent definitions. It ships as an importable package and a command-line tool with five commands: `check`, `show`, `eval`, `demo` and `version`.

There are no runtime dependencies and nothing to compile: the whole checker is roughly 2,600 lines of standard-library Python, and the test suite plus a seven-claim self-checking demo run in a few seconds.

![The pistis pipeline](docs/pipeline.svg)

## What it proves

Every output below is a real run on the files in [`examples/`](examples), captured on the repository as published (Windows, Python 3.13; paths shown relative to the project root). Numbers such as test counts and timings are measurements, not estimates; timings vary by machine.

| Operation | Command | Measured result |
| --- | --- | --- |
| Peano arithmetic | `pistis check examples/nat.pst` | exit 0; `examples/nat.pst: 9 declarations checked (12 symbols)`; includes `plus_comm` and `plus_assoc` |
| Boolean logic | `pistis check examples/bool.pst` | exit 0; `5 declarations checked (8 symbols)`; includes `not_not` and `and_comm` |
| Lists | `pistis check examples/list.pst` | exit 0; `5 declarations checked (8 symbols)`; includes `append_nil` and `append_assoc` |
| Empty type, products, negation | `pistis check examples/logic.pst` | exit 0; `8 declarations checked (11 symbols)`; includes `absurd`, `pair_fst_snd`, `contrapositive` |
| Addition computes | `pistis eval examples/nat.pst --term "plus (suc (suc zero)) (suc (suc zero))"` | type `Nat`; normal form `suc (suc (suc (suc zero)))` |
| A proof computes | `pistis eval examples/nat.pst --term "plus_comm (suc zero) (suc zero)"` | normal form `refl Nat (suc (suc zero))` |
| `J` computes on `refl` | `pistis eval examples/nat.pst --term "J Nat (fun a b _ => Eq Nat a b) (fun a => refl Nat a) zero zero (refl Nat zero)"` | type `Eq Nat zero zero`; normal form `refl Nat zero` |
| Append computes | `(cat examples/nat.pst; echo; cat examples/list.pst) \| pistis eval - --term "append Nat (cons Nat zero (nil Nat)) (cons Nat (suc zero) (nil Nat))"` | type `List Nat`; normal form `cons Nat zero (cons Nat (suc zero) (nil Nat))` |
| Generated eliminator | `pistis show examples/nat.pst` | `nat_elim : (P : Nat -> Type 0) -> P zero -> ((n : Nat) -> P n -> P (suc n)) -> (target : Nat) -> P target` |
| Wrong proof rejected | `pistis check examples/bad/mismatch.pst` | exit 1: `pistis: examples/bad/mismatch.pst: definition 'bad': the body of definition 'bad' has type Eq Nat zero zero, which is not Eq Nat zero (suc zero)` |
| Negative data rejected | `pistis check examples/bad/negative.pst` | exit 1: `pistis: examples/bad/negative.pst: data 'Bad': data type 'Bad' occurs in the type of argument 1 of constructor 'mk' in a position we do not support; only direct recursive arguments of type 'Bad ...' are allowed` |
| Syntax error location | `pistis check examples/bad/syntax.pst` | exit 1: `pistis: examples/bad/syntax.pst:4:11: expected an expression, but found ':='` |
| Self-checking tour | `pistis demo` | seven claims, each re-checked while it runs; final line `all 7 claims hold` |

The tests go further than the table: for every `n, m` in `0..4` the suite checks that `plus` reduces to the right numeral, for `n, m` in `0..3` that `plus_comm` applied to numerals reduces to `refl`, and that `append` / `append_assoc` compute on sample lists.

## Requirements and installation

* **Python 3.10 or newer** (the CI matrix runs 3.10, 3.11, 3.12 and 3.13 on Ubuntu, macOS and Windows).
* **Zero runtime dependencies** — only the standard library (`argparse`, `dataclasses`, `itertools`, `sys`, `typing` in the package; the tests add `ast`, `contextlib`, `io`, `os`, `py_compile`, `random`, `re`, `subprocess`, `tempfile`, `unittest`, `unittest.mock`, and `tools/smoke.py` adds `subprocess`).
* No network access, no environment variables, no configuration files.

Run it straight from a checkout with no installation:

```sh
git clone https://github.com/18971181532/pistis.git
cd pistis
python -m pistis version
python -m pistis check examples/nat.pst
```

Or install the distribution (`pistis-tt` on PyPI terms; the console command is `pistis`):

```sh
python -m pip install .
pistis version
pistis check examples/nat.pst
```

For development, `python -m pip install -e .` works as well; `python run_tests.py` and `python tools/smoke.py` need no installed package because they run from the project root.

## Usage

### Checking a program: `pistis check FILE`

`check` parses a file, resolves names, and type checks every declaration in order. On success it prints one summary line; on failure it prints one diagnostic to standard error and exits with code 1.

```sh
$ pistis check examples/nat.pst
examples/nat.pst: 9 declarations checked (12 symbols)
```

The summary counts user declarations (each `data` or `def`) and every name the program introduces (data types, constructors, generated eliminators and definitions). Passing `-` as `FILE` reads standard input and labels it `<stdin>`:

```sh
$ pistis check - < examples/bool.pst
<stdin>: 5 declarations checked (8 symbols)
```

### Showing signatures: `pistis show FILE`

`show` checks the file and prints, in source order, every data type with its constructors and generated eliminator, and every definition with its type.

```sh
$ pistis show examples/nat.pst
data Nat : Type 0
  zero : Nat
  suc : Nat -> Nat
  nat_elim : (P : Nat -> Type 0) -> P zero -> ((n : Nat) -> P n -> P (suc n)) -> (target : Nat) -> P target
def plus : Nat -> Nat -> Nat
def eq_sym : (A : Type 0) -> (x : A) -> (y : A) -> Eq A x y -> Eq A y x
def eq_trans : (A : Type 0) -> (x : A) -> (y : A) -> (z : A) -> Eq A x y -> Eq A y z -> Eq A x z
def cong_suc : (x : Nat) -> (y : Nat) -> Eq Nat x y -> Eq Nat (suc x) (suc y)
def plus_zero : (n : Nat) -> Eq Nat (plus n zero) n
def plus_suc : (n : Nat) -> (m : Nat) -> Eq Nat (plus n (suc m)) (suc (plus n m))
def plus_comm : (n : Nat) -> (m : Nat) -> Eq Nat (plus n m) (plus m n)
def plus_assoc : (a : Nat) -> (b : Nat) -> (c : Nat) -> Eq Nat (plus (plus a b) c) (plus a (plus b c))
```

For a data type with parameters, both the header and the parameterised constructors are shown; for example `pistis show examples/list.pst` starts with:

```text
data List (A : Type 0) : Type 0
  nil : (A : Type 0) -> List A
  cons : (A : Type 0) -> A -> List A -> List A
  list_elim : (A : Type 0) -> (P : List A -> Type 0) -> P (nil A) -> ((a : A) -> (xs : List A) -> P xs -> P (cons A a xs)) -> (target : List A) -> P target
```

### Evaluating definitions and terms: `pistis eval FILE NAME | --term TERM`

`eval` checks the file and then either normalizes a definition from the file or checks and normalizes a closed term in the file's environment. A definition is printed as its name, its declared type, and its full normal form (definitions are unfolded); a term is printed as the term text, its inferred type, and its normal form.

```sh
$ pistis eval examples/nat.pst plus
plus
  type        Nat -> Nat -> Nat
  normal form fun n m => nat_elim (fun _ => Nat) m (fun k ih => suc ih) n

$ pistis eval examples/nat.pst eq_sym
eq_sym
  type        (A : Type 0) -> (x : A) -> (y : A) -> Eq A x y -> Eq A y x
  normal form fun A x y p => J A (fun a b _ => Eq A b a) (fun a => refl A a) x y p

$ pistis eval examples/nat.pst --term "plus (suc (suc zero)) (suc (suc zero))"
plus (suc (suc zero)) (suc (suc zero))
  type        Nat
  normal form suc (suc (suc (suc zero)))
```

A proof is a term like any other, so evaluating it shows the computation hidden in the proof: `plus_comm` applied to concrete numerals reduces all the way to `refl`. A partially applied eliminator stays neutral and prints back with the eliminator name:

```sh
$ pistis eval examples/nat.pst --term "plus_comm (suc zero) (suc zero)"
plus_comm (suc zero) (suc zero)
  type        Eq Nat (plus (suc zero) (suc zero)) (plus (suc zero) (suc zero))
  normal form refl Nat (suc (suc zero))
```

`NAME` must be a definition (`def`); data types, constructors and eliminators are rejected with exit 3 (`no definition named 'Nat' in examples/nat.pst`). Exactly one of `NAME` and `--term` is required. Since `--term` is inferred before it is checked, the term must be inferable — an unannotated `fun x => x` is rejected with `cannot infer the type of an unannotated function`, and lambdas have to appear in checking positions such as a definition body or an argument of a function with a known type.

### Reading from standard input

`FILE` may be `-` for `check`, `show` and `eval`. Diagnostics from standard input use the label `<stdin>`, and `--term` parse errors always use `<term>`:

```sh
$ echo "def x : :=" | pistis check -
pistis: <stdin>:1:9: expected an expression, but found ':='
```

### The demo

`pistis demo` runs seven self-checking claims about the kernel and verifies each one before printing it; see [The demo](#the-demo) below.

### Errors

Pistis has two user-facing rejection classes, both exiting 1: parse errors (with `source:line:column`, one-based) and check errors (with the declaration as context, `data 'X'` or `definition 'x'`). Usage problems (bad arguments, unreadable files, unknown definition names) exit 3, and a bug in pistis itself exits 2 with `internal error:`. The three files under `examples/bad/` exercise the first two classes:

```sh
$ pistis check examples/bad/mismatch.pst
pistis: examples/bad/mismatch.pst: definition 'bad': the body of definition 'bad' has type Eq Nat zero zero, which is not Eq Nat zero (suc zero)

$ pistis check examples/bad/negative.pst
pistis: examples/bad/negative.pst: data 'Bad': data type 'Bad' occurs in the type of argument 1 of constructor 'mk' in a position we do not support; only direct recursive arguments of type 'Bad ...' are allowed

$ pistis check examples/bad/syntax.pst
pistis: examples/bad/syntax.pst:4:11: expected an expression, but found ':='
```

## The language

Pistis has two declaration forms and one expression grammar. The surface syntax is whitespace-insensitive: whitespace separates tokens, `--` starts a comment that runs to the end of the line, and newlines have no meaning. Identifiers start with a letter or `_` and continue with letters, digits, `_` or `'` (Unicode letters count as letters). The reserved words are `data`, `where`, `def`, `fun`, `Type`, `Eq`, `refl`, `J`. `Type` and `Type 0` both mean `Type 0`.

### Declarations

```text
data Nat : Type 0 where
  | zero : Nat
  | suc : (n : Nat) -> Nat

data List (A : Type 0) : Type 0 where
  | nil : List A
  | cons : (a : A) -> (xs : List A) -> List A

def plus : Nat -> Nat -> Nat :=
  fun n m => nat_elim (fun _ => Nat) m (fun k ih => suc ih) n

def id (A : Type 0) (x : A) : A := x
```

* A `data` declaration has a header `data Name (p1 : A1) ... (pk : Ak) : Type 0 where` followed by zero or more constructors `| c : T`. A data type with no constructors is allowed (`Void`). Data types always live in `Type 0`; `Type n` for `n > 0` is rejected. Parameters are a telescope: later parameter types may mention earlier parameters, and types that live in a higher universe are allowed as parameter types (for example `Some (F : Nat -> Type 0)`).
* A constructor type must be a (possibly empty) telescope of arguments ending in `Name p1 ... pk`, applied to the data parameters exactly as written in the header. Each argument type must itself be a type in `Type 0`.
* A recursive argument is one whose type is exactly `Name p1 ... pk`. Any other occurrence of `Name` in an argument type is rejected, whether negative (`Bad -> Bad`), nested (`Box Bad`), or hidden behind a transparent definition (`Id (Bad -> Bad)`). This single rule enforces strict positivity and the absence of nested recursion.
* `def name : T := body` adds a transparent definition. `def f (x : A) : B := body` is sugar for `def f : (x : A) -> B := fun x => body`. Definitions are non-recursive and may refer only to names declared earlier; a definition does not see itself (`def loop : Nat := loop` reports `unknown name 'loop'`).

The syntax of a whole program is:

```text
program   := decl*
decl      := data name ("(" name ":" expr ")")* ":" "Type" NUMBER? "where" ("|" name ":" expr)*
           | def name ("(" name ":" expr ")")* ":" expr ":=" expr
expr      := "fun" name+ "=>" expr
           | "(" name ":" expr ")" "->" expr
           | app "->" expr
           | app
app       := atom+
atom      := name | "Type" NUMBER?
           | "(" expr ")"
           | "Eq" atom atom atom
           | "refl" atom atom
           | "J" atom atom atom atom atom atom
```

Application is left-associative, so `f a b` is `(f a) b`; `A -> B` is a non-dependent function type and `(x : A) -> B` is a dependent one, both right-associative. `fun` binders are untyped names (`fun x y => ...`); the type of a lambda comes from the expected type at a checking position. The arguments of `Eq`, `refl` and `J` are atoms: a bare name, a parenthesised expression, or another `Eq`/`refl`/`J`/`Type` form. Hence `Eq Nat (suc zero) zero` and `refl Nat (suc zero)`, but `Eq Nat suc zero zero` is not accepted.

Inside a term, `_` is an ordinary identifier: `(x : A) -> B` can use `_` as a binder name when the variable is unused, and `fun _ => zero` is accepted. The printer preserves `_` for unused binders and invents a fresh name such as `x1` whenever a `_` or shadowed binder is actually used.

### Data types and eliminators

Every `data` declaration automatically introduces an eliminator named after the type with its first letter lower-cased and `_elim` appended (`Nat` → `nat_elim`, `List` → `list_elim`, `Void` → `void_elim`). For each constructor it adds a method argument; constructor arguments that are recursive get an induction hypothesis immediately after them.

For `Nat`, `List` and `Void` the generated types are:

```text
nat_elim  : (P : Nat -> Type 0) -> P zero -> ((n : Nat) -> P n -> P (suc n)) -> (target : Nat) -> P target
list_elim : (A : Type 0) -> (P : List A -> Type 0) -> P (nil A) -> ((a : A) -> (xs : List A) -> P xs -> P (cons A a xs)) -> (target : List A) -> P target
void_elim : (P : Void -> Type 0) -> (target : Void) -> P target
```

The generated type is itself checked by the kernel before it is registered. In the generated signature, parameters and arguments whose names would clash with existing global names are renamed (`fst1` in the example below), and parameters are always applied to constructors explicitly: `cons A a xs`, `nil A`, `nat_elim (fun _ => Nat) m (fun k ih => suc ih) n`. Reduction rule (iota): when the scrutinee is a constructor of the same data type,

```text
d_elim p... P m1 ... mc (c_j p... a1 ... ar)  ≡  m_j a1 ... ar (ih for each recursive a_k)
```

where each induction hypothesis is `d_elim p... P m1 ... mc a_k`. If the scrutinee is a variable or a neutral term the eliminator stays neutral.

Parameters are ordinary binders. The following dependent type is accepted because `F n` is a type in `Type 0`:

```text
data Some (F : Nat -> Type 0) : Type 0 where
  | pack : (n : Nat) -> (x : F n) -> Some F
```

and generates `some_elim : (F : Nat -> Type 0) -> (P : Some F -> Type 0) -> ((n : Nat) -> (x : F n) -> P (pack F n x)) -> (target : Some F) -> P target`.

### The identity type

```text
Eq     : (A : Type 0) -> A -> A -> Type 0          -- written Eq A x y
refl   : (A : Type 0) -> (x : A) -> Eq A x x       -- written refl A x
J      : (A : Type 0)
      -> (P : (x : A) -> (y : A) -> Eq A x y -> Type 0)
      -> ((x : A) -> P x x (refl A x))
      -> (x : A) -> (y : A) -> Eq A x y -> P x y p
```

The type argument of `Eq`, `refl` and `J` may live in any universe (`Eq (Type 0) Nat Nat : Type 1` is well-typed), and `Eq A x y` lives in the same universe as `A`. The motive of `J` must return a type in `Type 0`; `Type 1` motives are rejected. `J` reduces when the proof is convertible to `refl A a` at the same type and endpoints: `J A P b a a (refl A a)` becomes `b a`. With a neutral or mismatched proof, `J` stays neutral.

### Example proofs

`examples/nat.pst` defines addition through `nat_elim` and derives symmetry, transitivity and congruence of `suc` from `J`, then proves `plus_comm` and `plus_assoc` by induction. Two representative definitions:

```text
def eq_sym : (A : Type 0) -> (x : A) -> (y : A) -> Eq A x y -> Eq A y x :=
  fun A x y p => J A (fun a b _ => Eq A b a) (fun a => refl A a) x y p

def plus_comm : (n : Nat) -> (m : Nat) -> Eq Nat (plus n m) (plus m n) :=
  fun n m => nat_elim (fun k => Eq Nat (plus k m) (plus m k))
    (eq_sym Nat (plus m zero) m (plus_zero m))
    (fun k ih => eq_trans Nat (suc (plus k m)) (suc (plus m k)) (plus m (suc k))
      (cong_suc (plus k m) (plus m k) ih)
      (eq_sym Nat (plus m (suc k)) (suc (plus m k)) (plus_suc m k))) n
```

The other files in `examples/` follow the same style: `bool.pst` (double negation and commutativity of `and`), `list.pst` (append, congruence of `cons`, `append_nil`, `append_assoc`) and `logic.pst` (empty type and its eliminator, products, `fst`/`snd`, surjective pairing, contraposition, negation as `A -> Void`).

### What the kernel believes

![What the kernel believes](docs/identities.svg)

### Error messages

Parse errors have the form `<source>:<line>:<column>: <message>` (one-based); check errors are attributed to the enclosing declaration. Messages are specific and mention the names involved. Representative messages measured from the suite:

| Area | Example message |
| --- | --- |
| Parsing | `expected 'where' after the header of data type 'Nat'` |
| Parsing | `expected an expression, but found ':='` |
| Parsing | `'_' cannot be used as a constructor name` |
| Name resolution | `unknown name 'missing'` |
| Unannotated lambda | `cannot infer the type of an unannotated function` |
| Application | `cannot apply a term of type Nat, because it is not a function type` |
| Type mismatch | `the argument has type Bool, which is not Nat` |
| Function type | `the domain of a function type must be a type, but it has type Nat` |
| Universe | `the body of definition 'bad' has type Type 1, which is not Nat` |
| Definition | `the name 'x' is already declared` |
| Data | `data type 'Bad' must live in Type 0, not Type 1` |
| Data | `the type of argument 'A' of constructor 'u' lives in Type 1, but every constructor argument must be a type in Type 0` |
| Data | `recursive argument 'x' of constructor 'mk' must be 'D' applied to the data parameters exactly` |
| Positivity | `data type 'Bad' occurs in the type of argument 1 of constructor 'mk' in a position we do not support; only direct recursive arguments of type 'Bad ...' are allowed` |
| Eliminator | `the name 'nat_elim', needed for the eliminator of data type 'Nat', is already declared` |
| Identity type | `the motive of J has type Nat, which is not (x : Nat) -> (y : Nat) -> Eq Nat x y -> Type 0` |
| Identity type | `the proof argument of J has type Eq Nat zero zero, which is not Eq Nat zero (suc zero)` |

## Exit codes

| Code | Meaning | Examples |
| --- | --- | --- |
| `0` | Success | `check`/`show`/`eval`/`demo`/`version` succeeded; `--help`; `--version`; a broken pipe |
| `1` | Rejected input | A parse error or a check error (type mismatch, unknown name, failed positivity, bad eliminator use, …) |
| `2` | Internal error | A bug in pistis itself (for example an unreachable evaluator state or an unfolding-step cap); reported as `pistis: internal error: ...` |
| `3` | Usage error | Unknown command or option, missing file, unreadable or non-UTF-8 file, `eval` given both or neither of `NAME` and `--term`, `eval` given a name that is not a definition |

## Command reference

| Command | Arguments | Behaviour |
| --- | --- | --- |
| `pistis check FILE` | `FILE` is a path or `-` | Parse and check every declaration; print the summary line; exit 0 or 1 |
| `pistis show FILE` | `FILE` is a path or `-` | Check the file, then print data headers, constructors, eliminators and definitions in source order |
| `pistis eval FILE NAME` | `NAME` names a `def` | Check the file, then print the definition's name, type and full normal form |
| `pistis eval FILE --term TERM` | `TERM` is a closed term | Check the file, then infer, check, evaluate and print `TERM`, its type and its normal form (title is the stripped term text) |
| `pistis demo` | — | Run the seven self-checking claims; exit 0 or 2 |
| `pistis version` | — | Print `pistis 1.0.0` |
| `pistis --help` | — | Print usage for the program and each subcommand (`pistis eval --help`, …) |
| `pistis --version` | — | Same as `pistis version` |

There are no options other than `--term` for `eval`, `--version`, and `-h`/`--help`.

## The demo

`pistis demo` prints nine lines and exits 0 only if every claim verifies while it runs. Each claim is recomputed from sources embedded in `pistis/demo.py`; a failed claim raises an internal error rather than printing a success line.

```text
$ pistis demo
pistis 1.0.0 demo: checking 7 claims
  [1/7] plus_comm checks: (n : Nat) -> (m : Nat) -> Eq Nat (plus n m) (plus m n)
  [2/7] plus (suc (suc zero)) (suc (suc zero)) normalizes to suc (suc (suc (suc zero)))
  [3/7] not (not true) normalizes to true, and not_not is proved
  [4/7] append_assoc is proved for List
  [5/7] a wrong proof is rejected (refl cannot prove zero = suc zero)
  [6/7] a negative data type is rejected (positivity check)
  [7/7] Type 0 lives in Type 1, not in Type 0 (the universe hierarchy)
all 7 claims hold
```

Claims 1–4 verify positive results (checking a theorem, normalizing arithmetic, normalizing a double negation and checking `not_not`, checking `append_assoc`). Claims 5–7 verify that bad inputs are rejected with the expected diagnostic fragment. The helper `_must` turns any missed expectation into an `InternalError`, so the demo fails loudly instead of printing a stale line.

## Tests

The suite uses only `unittest` and the standard library. From the project root:

```sh
python run_tests.py        # or: python run_tests.py -v
```

Measured output on the published tree (the elapsed time is machine-dependent):

```text
$ python run_tests.py
<one dot per test>
----------------------------------------------------------------------
Ran 550 tests in 2.9s

OK
```

The 550 tests are grouped into eleven modules:

| Module | Tests | What it checks |
| --- | --- | --- |
| `tests/test_parser.py` | 79 | Tokens and positions, comments, every expression and declaration form, parse-error wording and locations, surface round trips |
| `tests/test_syntax.py` | 30 | `shift`, `uses_var`, `apply_many`, immutable surface/core nodes, position metadata ignored in equality |
| `tests/test_errors.py` | 18 | Exception classes, `<source>:<line>:<column>` formatting, `where` prefixes, distinct error types |
| `tests/test_printer.py` | 57 | Precedence and parentheses for every constructor, binder folding and renaming, `Eq`/`refl`/`J` arguments, parse-print-parse stability |
| `tests/test_nbe.py` | 74 | Evaluation to values, closures, beta, constructor saturation, iota, `J` reduction and stuckness, conversion (including eta), readback, unfolding, step cap |
| `tests/test_kernel.py` | 134 | Resolution and scoping, `infer`/`check` rules and every error path, data declaration validation, positivity, parameterised eliminators, definitions, examples, failed-declaration rollback |
| `tests/test_report.py` | 25 | Pluralisation, data/def headers, `show` lines in order, summary counts, `eval` lines |
| `tests/test_demo.py` | 20 | The exact nine-line demo output, determinism, `_must` / `_rejected` helpers, embedded snippets |
| `tests/test_cli.py` | 52 | Every command, `--help`/`--version`, stdin, missing/non-UTF-8 files, exit codes 0/1/2/3, mocked internal errors and broken pipes |
| `tests/test_properties.py` | 34 | Independent arithmetic and Boolean models, theorem normalization to `refl`, random surface/core round trips, shift laws, conversion equivalence matrix, type preservation under normalization |
| `tests/test_package.py` | 27 | Version and metadata agreement, module layering and stdlib-only imports, documentation headings, workflow matrix, example files, compilation |

Two additional entry points are used by CI:

```sh
python tools/smoke.py
```

runs 24 checks through real `python -m pistis` subprocesses (all examples, stdin equivalence, error exits, demo, help) and prints `smoke: 24 checks passed`. On the development Windows machine this takes about 28 seconds because each check starts a fresh interpreter.

```sh
python -m pistis demo
```

runs the seven claims. The CI workflow (`.github/workflows/tests.yml`) runs `run_tests.py`, the demo, the smoke test, a one-line Python cross-check of normalization results, and finally `pip install .` followed by the installed `pistis` console script on Ubuntu, macOS and Windows across Python 3.10–3.13.

## Project layout

```text
pistis/
├── .github/workflows/tests.yml   # CI: 3 OS x Python 3.10-3.13
├── .gitattributes                # text eol=lf for every tracked text format
├── .gitignore
├── LICENSE                       # MIT
├── README.md
├── pyproject.toml                # distribution pistis-tt 1.0.0, script pistis -> pistis.cli:main
├── run_tests.py                  # unittest discovery runner (16 lines)
├── docs/
│   ├── pipeline.svg              # source -> parse -> resolve -> check -> NBE -> report (160 lines)
│   └── identities.svg            # the kernel's six rule groups (118 lines)
├── examples/
│   ├── nat.pst                   # Nat, plus, eq_sym, eq_trans, cong_suc, plus_zero, plus_suc, plus_comm, plus_assoc
│   ├── bool.pst                  # Bool, not, not_not, and, and_comm
│   ├── list.pst                  # List, append, cong_cons, append_nil, append_assoc
│   ├── logic.pst                 # Void, absurd, Prod, fst, snd, pair_fst_snd, contrapositive, not
│   └── bad/
│       ├── mismatch.pst          # refl cannot prove zero = suc zero
│       ├── negative.pst          # (Bad -> Bad) -> Bad is rejected
│       └── syntax.pst            # def bad : := zero
├── pistis/                       # the package, 2,643 lines
│   ├── __init__.py               # version only (3 lines)
│   ├── __main__.py               # python -m pistis (8 lines)
│   ├── errors.py                 # PistisError, ParseError, CheckError, UsageError, InternalError (43 lines)
│   ├── syntax.py                 # surface and core terms, shift, uses_var, apply_many (264 lines)
│   ├── parser.py                 # tokenizer and recursive-descent parser with positions (343 lines)
│   ├── printer.py                # precedence-aware printer, binder renaming, surface printer (226 lines)
│   ├── nbe.py                    # values, evaluation, vapp/iota/J, conversion, readback (501 lines)
│   ├── kernel.py                 # environment, resolve, infer/check, data and eliminator generation, defs (863 lines)
│   ├── report.py                 # headers, show lines, summaries, eval lines (64 lines)
│   ├── demo.py                   # seven self-checking claims (142 lines)
│   └── cli.py                    # argument parsing, commands, exit codes, stdin (186 lines)
├── tests/                        # 4,910 lines
│   ├── __init__.py
│   ├── support.py                # shared snippets, env builders, error assertions, CLI capture
│   ├── test_cli.py   test_demo.py   test_errors.py   test_kernel.py   test_nbe.py
│   ├── test_package.py   test_parser.py   test_printer.py   test_properties.py
│   └── test_report.py   test_syntax.py
└── tools/
    └── smoke.py                  # 24 real-subprocess checks (219 lines)
```

The package is layered strictly downward: `errors` and `syntax` depend on nothing else; `parser` and `printer` use `syntax` (and `errors`); `nbe` uses `syntax` and `errors`; `kernel` is the only module that combines them; `report`, `demo` and `cli` sit on top. The layering is enforced by `tests/test_package.py`.

## Design notes and limits

### The trusted base

Everything the checker trusts lives in two modules: `kernel.py` (name resolution, bidirectional typing, data declarations, eliminator generation, definitions) and `nbe.py` (values, evaluation, conversion, readback). The parser, printer, report and CLI are not trusted for soundness: they can be replaced without changing which programs are accepted, because `check_source` re-resolves the parsed surface tree from scratch and all equality decisions are made by `conv` on semantic values. The test suite nevertheless tests every layer, including parser positions and printer round trips.

### Bidirectional checking

Terms are split into inferable and checkable forms. `infer` synthesises a type for variables, constants, universes, function types, applications, `Eq`, `refl` and `J`; lambdas are not inferable (`cannot infer the type of an unannotated function`). `check` compares an inferred type against an expected one using conversion, except for lambdas: against an expected `(x : A) -> B`, the binder is pushed into the context and the body is checked against `B` applied to the fresh variable. This is why `def` binders are elaborated to `fun` and why lambdas in argument positions work when the function type is known, as in `nat_elim (fun _ => Nat) ...`.

The universe hierarchy is stratified: `Type l : Type (l + 1)`, and a function type `(x : A) -> B` lives at the maximum of the levels of `A` and `B`. Data types are restricted to `Type 0`, and constructor argument types must live in `Type 0`; this is what keeps the system predicative: allowing a constructor argument such as `(A : Type 0)` inside a `Type 0` data type would be impredicative, so `data U : Type 0 where | u : (A : Type 0) -> U` is rejected. `Eq`/`refl` may be formed at any universe, but `J` eliminates only into `Type 0` and the generated eliminators likewise target `Type 0`.

### Normalization by evaluation

The kernel never substitutes into syntax trees. `eval_term` turns a term and an environment into semantic values: functions are closures, a saturated constructor is a `VCtor`, a saturated data constant is a `VData`, a stuck computation is a neutral with a head (`HVar` for local variables, `HConst` for data/constructors/eliminators/`J`, `HDef` for definitions) and a spine. `vapp` performs beta steps, constructor saturation, eliminator iota steps and `J`-on-`refl` steps on the spot. Conversion compares values directly, using eta for functions (both lambdas, or a lambda against a neutral function) and fresh variables at each function type. Definition heads stay named until conversion or iota needs to see through them; `force_whnf` unfolds them lazily, applying stored arguments. Readback turns a value into a core term using de Bruijn indices at a given depth; with `unfold=True` it unfolds definitions first, which is what `pistis eval` prints as the normal form, while the default keeps definition names in types.

The evaluator keeps two explicit safeguards for bugs rather than user errors: unfolding more than 10,000 definition heads in one `force_whnf` raises `InternalError`, and reading back an unbound variable level raises `InternalError`. Both exit 2 through the CLI. In the intended fragment, well-typed terms normalize: definitions cannot be recursive, pattern matching is exhausted by constructor shapes, and recursive arguments are structurally smaller.

### Data types and eliminators

Data types are parameterised but not indexed: a constructor must return `D p1 ... pk` with the header parameters in order, and recursive arguments must be exactly `D p1 ... pk`. This is deliberately narrower than full inductive families: it keeps the generated eliminator type simple and gives structural recursion for free, while rejecting non-uniform recursion and swapped parameters. Strict positivity is checked semantically, not syntactically: after resolving and evaluating each constructor argument type, `_mentions_data` traverses the value (forcing definitions) and looks for the data type anywhere in a non-recursive argument. A recursive argument is accepted only when the argument type evaluates to `VData(name, params)` with params convertible to the parameter neutrals; if the data name occurs anywhere else in an argument type, it is rejected. That catches direct negatives, nested occurrences such as `Box Bad`, and occurrences hidden behind definitions such as `Id (Bad -> Bad)`.

The eliminator type is generated in surface syntax, resolved and type checked by the same kernel, so a bug in generation would be caught by the kernel before any user code runs. Generated binder names are chosen to avoid all existing globals, which is why a data parameter named `fst` next to a global `fst` becomes `fst1` in the eliminator.

### What is deliberately missing

* **No indexed families, no mutual recursion, no nested or higher-order recursive occurrences.** Only direct recursive arguments of type `D params` are allowed, and a data declaration can only mention itself (a data type cannot mention a data type declared later).
* **No large elimination.** Eliminator motives and `J` motives must land in `Type 0`; you cannot eliminate a `Nat` into `Type 1`.
* **No universe polymorphism and no cumulativity.** Universes are explicit integer levels and conversion requires exact level equality. (`Type` without a number is `Type 0`.)
* **No implicit arguments, no metavariables or unification, no tactics, no coercions, no holes, and no pattern-matching syntax.** Computation is expressed through generated eliminators; proofs are constructed explicitly with `fun`, `J`, and eliminators.
* **No recursive or mutually recursive definitions.** A definition only sees earlier global names, not itself or later ones.
* **No operator precedence or notation.** Applications are juxtaposition; parentheses are used wherever the grammar needs them.
* **No arbitrary constructor parameter inference.** Constructors of parameterised data types must be applied to their parameters explicitly (`cons Nat zero xs`).
* **No error recovery.** The parser stops at the first syntax error and the checker stops at the first declaration that fails. Nothing is printed for declarations after the failure. (On the positive side, a rejected `data` declaration rolls back every name and registry entry it tried to add, so an environment passed via the API is not left half-updated; this is tested.)
* **No cache or incremental checking across processes.** Within one API call, `check_source` can extend an existing `Environment`, and definitions are stored in that environment, but no conversion or normalization results are memoized.

### Honest limits of the verification approach

Pistis is an educational proof assistant and checker, not a formally verified system. The kernel is small and written to be read, and the test suite exercises positive and negative paths extensively, but the checker is the kernel itself: there is no second, independent proof checker (unlike the sibling project `knot`, which re-verifies its certificates with an independent oracle). The property tests compare arithmetic and Boolean results against independent Python models, test conversion as an equivalence relation on a matrix of values, check eta and J computation on concrete terms, and check that normal forms stay well typed — they do not constitute a mechanized proof of soundness or normalization. The demo's seven claims are self-checks of concrete outcomes, not a proof of the kernel's soundness.

## License

MIT — see [`LICENSE`](LICENSE).
