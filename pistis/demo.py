"""A self-checking tour of the kernel: seven claims, each verified on the spot."""

from . import __version__
from .errors import CheckError, InternalError
from .kernel import check_source, check_term
from .nbe import eval_term, readback
from .printer import format_term

NAT_DEMO = r"""
data Nat : Type 0 where
  | zero : Nat
  | suc : (n : Nat) -> Nat

def plus : Nat -> Nat -> Nat :=
  fun n m => nat_elim (fun _ => Nat) m (fun k ih => suc ih) n

def eq_sym : (A : Type 0) -> (x : A) -> (y : A) -> Eq A x y -> Eq A y x :=
  fun A x y p => J A (fun a b _ => Eq A b a) (fun a => refl A a) x y p

def eq_trans : (A : Type 0) -> (x : A) -> (y : A) -> (z : A) -> Eq A x y -> Eq A y z -> Eq A x z :=
  fun A x y z p q => J A (fun a b _ => (c : A) -> Eq A b c -> Eq A a c) (fun a c r => r) x y p z q

def cong_suc : (x : Nat) -> (y : Nat) -> Eq Nat x y -> Eq Nat (suc x) (suc y) :=
  fun x y p => J Nat (fun a b _ => Eq Nat (suc a) (suc b)) (fun a => refl Nat (suc a)) x y p

def plus_zero : (n : Nat) -> Eq Nat (plus n zero) n :=
  fun n => nat_elim (fun k => Eq Nat (plus k zero) k) (refl Nat zero)
    (fun k ih => cong_suc (plus k zero) k ih) n

def plus_suc : (n : Nat) -> (m : Nat) -> Eq Nat (plus n (suc m)) (suc (plus n m)) :=
  fun n m => nat_elim (fun k => Eq Nat (plus k (suc m)) (suc (plus k m))) (refl Nat (suc m))
    (fun k ih => cong_suc (plus k (suc m)) (suc (plus k m)) ih) n

def plus_comm : (n : Nat) -> (m : Nat) -> Eq Nat (plus n m) (plus m n) :=
  fun n m => nat_elim (fun k => Eq Nat (plus k m) (plus m k))
    (eq_sym Nat (plus m zero) m (plus_zero m))
    (fun k ih => eq_trans Nat (suc (plus k m)) (suc (plus m k)) (plus m (suc k))
      (cong_suc (plus k m) (plus m k) ih)
      (eq_sym Nat (plus m (suc k)) (suc (plus m k)) (plus_suc m k))) n
"""

BOOL_DEMO = r"""
data Bool : Type 0 where
  | false : Bool
  | true : Bool

def not : Bool -> Bool :=
  fun b => bool_elim (fun _ => Bool) true false b

def not_not : (b : Bool) -> Eq Bool (not (not b)) b :=
  fun b => bool_elim (fun x => Eq Bool (not (not x)) x) (refl Bool false) (refl Bool true) b
"""

LIST_DEMO = r"""
data List (A : Type 0) : Type 0 where
  | nil : List A
  | cons : (a : A) -> (xs : List A) -> List A

def append : (A : Type 0) -> List A -> List A -> List A :=
  fun A xs ys => list_elim A (fun _ => List A) ys (fun a x ih => cons A a ih) xs

def cong_cons : (A : Type 0) -> (a : A) -> (xs : List A) -> (ys : List A) ->
    Eq (List A) xs ys -> Eq (List A) (cons A a xs) (cons A a ys) :=
  fun A a xs ys p => J (List A) (fun u v _ => Eq (List A) (cons A a u) (cons A a v))
    (fun u => refl (List A) (cons A a u)) xs ys p

def append_assoc : (A : Type 0) -> (xs : List A) -> (ys : List A) -> (zs : List A) ->
    Eq (List A) (append A (append A xs ys) zs) (append A xs (append A ys zs)) :=
  fun A xs ys zs => list_elim A
    (fun x => Eq (List A) (append A (append A x ys) zs) (append A x (append A ys zs)))
    (refl (List A) (append A ys zs))
    (fun a x ih => cong_cons A a (append A (append A x ys) zs) (append A x (append A ys zs)) ih)
    xs
"""

WRONG_PROOF = NAT_DEMO + """
def bad : Eq Nat zero (suc zero) := refl Nat zero
"""

NEGATIVE_DATA = """
data Bad : Type 0 where
  | mk : (Bad -> Bad) -> Bad
"""

UNIVERSE_PROOF = """
def bad : Type 0 := Type 0
"""


def _must(condition, message):
    if not condition:
        raise InternalError("demo claim failed: %s" % message)


def _normal_form(env, term_text):
    core, _ty = check_term(env, term_text)
    value = eval_term(env.world, (), core)
    return format_term(readback(env.world, value, 0, unfold=True))


def _rejected(text, fragment):
    try:
        check_source(text, "<demo>")
    except CheckError as error:
        _must(fragment in error.message, "the rejection did not mention %r: %s" % (fragment, error))
        return
    raise InternalError("demo claim failed: expected a rejection mentioning %r" % fragment)


def run_demo():
    print("pistis %s demo: checking 7 claims" % __version__)

    env = check_source(NAT_DEMO, "<demo>")
    expected_type = "(n : Nat) -> (m : Nat) -> Eq Nat (plus n m) (plus m n)"
    actual_type = format_term(env.entries["plus_comm"].type_core)
    _must(actual_type == expected_type, "plus_comm has type %s" % actual_type)
    print("  [1/7] plus_comm checks: %s" % actual_type)

    normal = _normal_form(env, "plus (suc (suc zero)) (suc (suc zero))")
    _must(normal == "suc (suc (suc (suc zero)))", "2 + 2 gave %s" % normal)
    print("  [2/7] plus (suc (suc zero)) (suc (suc zero)) normalizes to %s" % normal)

    bool_env = check_source(BOOL_DEMO, "<demo>")
    _must("not_not" in bool_env.entries, "not_not is missing")
    normal = _normal_form(bool_env, "not (not true)")
    _must(normal == "true", "not (not true) gave %s" % normal)
    print("  [3/7] not (not true) normalizes to %s, and not_not is proved" % normal)

    list_env = check_source(LIST_DEMO, "<demo>")
    _must("append_assoc" in list_env.entries, "append_assoc is missing")
    print("  [4/7] append_assoc is proved for List")

    _rejected(WRONG_PROOF, "which is not Eq Nat zero (suc zero)")
    print("  [5/7] a wrong proof is rejected (refl cannot prove zero = suc zero)")

    _rejected(NEGATIVE_DATA, "only direct recursive arguments")
    print("  [6/7] a negative data type is rejected (positivity check)")

    _rejected(UNIVERSE_PROOF, "has type Type 1, which is not Type 0")
    print("  [7/7] Type 0 lives in Type 1, not in Type 0 (the universe hierarchy)")

    print("all 7 claims hold")
