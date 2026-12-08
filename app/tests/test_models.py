"""Finite models, alpha-equivalence and the model search (phl245/logic/models.py).

The soundness checks use their own evaluator, written here separately from models.py: it removes a
quantifier by substituting each member of the universe for the variable (models.py keeps an assignment
instead, and its search works on many models at once with bitwise operations), and it reads models back
from the text that describe_model prints."""
import itertools
import random
import re
import time
import unittest
from dataclasses import dataclass
from unittest import mock

from phl245.logic import models
from phl245.logic.models import (Coverage, Model, SignatureError, describe_model, evaluate,
                                 find_difference, model_count, signature)
from phl245.logic.syntax import (ALL, AND, IFF, IMP, OR, SOME, Atom, Bin, Eq, Name, Not, Op, Pred, Quant,
                                 Var, alpha_equal, free_variables, parse, show)


# ------------------------------------------------------------------ independent evaluator

@dataclass(frozen=True)
class Member:
    """A member of the universe put in place of a variable."""
    value: int


def subst_term(t, var, d):
    if isinstance(t, Var):
        return Member(d) if t.name == var else t
    if isinstance(t, Op):
        return Op(t.name, tuple(subst_term(s, var, d) for s in t.args))
    return t


def subst(f, var, d):
    if isinstance(f, Atom):
        return f
    if isinstance(f, Pred):
        return Pred(f.name, tuple(subst_term(t, var, d) for t in f.args))
    if isinstance(f, Eq):
        return Eq(subst_term(f.left, var, d), subst_term(f.right, var, d))
    if isinstance(f, Not):
        return Not(subst(f.sub, var, d))
    if isinstance(f, Bin):
        return Bin(f.op, subst(f.left, var, d), subst(f.right, var, d))
    if f.var == var:                       # the inner quantifier binds var: nothing to replace
        return f
    return Quant(f.q, f.var, subst(f.sub, var, d))


def denote(t, m):
    if isinstance(t, Member):
        return t.value
    if isinstance(t, Name):
        return m["names"][t.name]
    if isinstance(t, Op):
        return m["ops"][t.name][tuple(denote(s, m) for s in t.args)]
    raise AssertionError(f"free variable {t}")


def truth(f, m) -> bool:
    if isinstance(f, Atom):
        return m["atoms"][f.name]
    if isinstance(f, Pred):
        return tuple(denote(t, m) for t in f.args) in m["preds"].get(f.name, set())
    if isinstance(f, Eq):
        return denote(f.left, m) == denote(f.right, m)
    if isinstance(f, Not):
        return not truth(f.sub, m)
    if isinstance(f, Bin):
        a, b = truth(f.left, m), truth(f.right, m)
        return {AND: a and b, OR: a or b, IMP: (not a) or b, IFF: a == b}[f.op]
    values = [truth(subst(f.sub, f.var, d), m) for d in range(m["size"])]
    return all(values) if f.q == ALL else any(values)


def read_model(text: str) -> dict:
    """Read describe_model's text back: 'UD: {0, 1}', 'F: {0}', 'L: {(0,1)}', 'P: true', 'a: 0',
    'f: f(0)=1, f(1)=0'."""
    m = {"size": 0, "preds": {}, "atoms": {}, "names": {}, "ops": {}}
    for line in text.splitlines():
        letter, _, rest = line.partition(": ")
        if letter == "UD":
            m["size"] = len(re.findall(r"\d+", rest))
        elif letter in "PQRSTUVWXYZ":
            m["atoms"][letter] = rest == "true"
        elif letter.isupper():
            pairs = re.findall(r"\(([\d,]+)\)", rest)
            if pairs:
                m["preds"][letter] = {tuple(int(x) for x in p.split(",")) for p in pairs}
            else:
                m["preds"][letter] = {(int(x),) for x in re.findall(r"\d+", rest)}
        elif rest.isdigit():
            m["names"][letter] = int(rest)
        else:
            m["ops"][letter] = {tuple(int(x) for x in args.split(",")): int(v)
                                for args, v in re.findall(r"\w\(([\d,]+)\)=(\d+)", rest)}
    return m


def every_model(size, atoms, preds, names, ops=()):
    """Every model of a size, as dicts, written out independently of models.py (ops: one-place
    operation symbols)."""
    pred_slots = [(p, t) for p, k in preds for t in itertools.product(range(size), repeat=k)]
    tables = list(itertools.product(range(size), repeat=size))
    for atom_values in itertools.product((False, True), repeat=len(atoms)):
        for bits in itertools.product((False, True), repeat=len(pred_slots)):
            for name_values in itertools.product(range(size), repeat=len(names)):
                for op_tables in itertools.product(tables, repeat=len(ops)):
                    ext = {p: set() for p, _ in preds}
                    for (p, t), on in zip(pred_slots, bits):
                        if on:
                            ext[p].add(t)
                    yield {"size": size, "preds": ext, "atoms": dict(zip(atoms, atom_values)),
                           "names": dict(zip(names, name_values)),
                           "ops": {o: {(d,): v for d, v in enumerate(table)}
                                   for o, table in zip(ops, op_tables)}}


def as_model(m: dict) -> Model:
    return Model(m["size"], m["preds"], m["atoms"], m["names"], m["ops"])


# ------------------------------------------------------------------ random sentences

PREDS = [("F", 1), ("G", 1), ("L", 2)]
NAMES = ["a", "b"]
ATOMS = ["P"]


OPS = ["f"]          # a one-place operation symbol, used in some of the random sentences


def random_term(rng, bound, ops=False):
    pool = [Var(v) for v in bound] + [Name(n) for n in NAMES]
    t = rng.choice(pool)
    if ops and rng.random() < 0.25:
        return Op("f", (t,))
    return t


def random_formula(rng, depth, bound=(), ops=False):
    """A random formula whose variables are all in `bound` (so a sentence when bound is empty)."""
    if depth == 0 or rng.random() < 0.25:
        kind = rng.random()
        if kind < 0.1:
            return Atom("P")
        if kind < 0.2:
            return Eq(random_term(rng, bound, ops), random_term(rng, bound, ops))
        letter, k = rng.choice(PREDS)
        return Pred(letter, tuple(random_term(rng, bound, ops) for _ in range(k)))
    kind = rng.random()
    if kind < 0.2:
        return Not(random_formula(rng, depth - 1, bound, ops))
    if kind < 0.55:
        var = rng.choice("xyz")
        return Quant(rng.choice((ALL, SOME)), var,
                     random_formula(rng, depth - 1, tuple(bound) + (var,), ops))
    return Bin(rng.choice((AND, OR, IMP, IFF)), random_formula(rng, depth - 1, bound, ops),
               random_formula(rng, depth - 1, bound, ops))


def tweak(rng, f):
    """A small change somewhere in f (often keeps it equivalent, often not)."""
    if isinstance(f, Quant) and rng.random() < 0.5:
        return Quant(SOME if f.q == ALL else ALL, f.var, f.sub)
    if isinstance(f, Bin) and rng.random() < 0.5:
        return Bin(f.op, f.right, f.left) if rng.random() < 0.5 else \
            Bin(rng.choice((AND, OR, IMP, IFF)), f.left, f.right)
    if isinstance(f, Not):
        return f.sub if rng.random() < 0.5 else Not(tweak(rng, f.sub))
    if isinstance(f, (Quant,)):
        return Quant(f.q, f.var, tweak(rng, f.sub))
    if isinstance(f, Bin):
        return Bin(f.op, tweak(rng, f.left), f.right) if rng.random() < 0.5 else \
            Bin(f.op, f.left, tweak(rng, f.right))
    return Not(f)


# ------------------------------------------------------------------------- tests

class Evaluate(unittest.TestCase):
    def test_monadic(self):
        m = Model(3, preds={"F": {0, 1}, "G": {0, 1, 2}})
        self.assertTrue(evaluate(parse("∀x(Fx → Gx)"), m))
        self.assertFalse(evaluate(parse("∀xFx"), m))
        self.assertTrue(evaluate(parse("∃x∼Fx"), m))
        self.assertFalse(evaluate(parse("∃x(Fx ∧ ∼Gx)"), m))

    def test_nested_quantifiers_and_order(self):
        # everyone loves someone, but nobody is loved by everyone
        m = Model(3, preds={"L": {(0, 1), (1, 2), (2, 0)}})
        self.assertTrue(evaluate(parse("∀x∃yL(xy)"), m))
        self.assertFalse(evaluate(parse("∃y∀xL(xy)"), m))
        self.assertFalse(evaluate(parse("∃xL(xx)"), m))
        self.assertTrue(evaluate(parse("∀x∀y(L(xy) → ∼L(yx))"), m))

    def test_vacuous_quantification(self):
        for p in (True, False):
            m = Model(2, preds={"F": {1}}, atoms={"P": p}, names={"a": 1})
            self.assertEqual(evaluate(parse("∀xP"), m), p)
            self.assertEqual(evaluate(parse("∃xP"), m), p)
            self.assertTrue(evaluate(parse("∀xFa"), m))
            self.assertTrue(evaluate(parse("∃y∀xFa"), m))

    def test_rebinding_the_same_variable(self):
        m = Model(2, preds={"F": {0}, "G": {1}})
        # the inner ∃x binds the x of Gx, so this is ∀x Fx ∧ ∃x Gx in effect (false: 1 is not F)
        self.assertFalse(evaluate(parse("∀x(Fx ∧ ∃xGx)"), m))
        self.assertTrue(evaluate(parse("∃x(Fx ∧ ∃xGx)"), m))
        self.assertTrue(evaluate(parse("∀x∃xGx"), m))

    def test_identity_and_names(self):
        m = Model(2, preds={"F": {0}}, names={"a": 0, "b": 0, "c": 1})
        self.assertTrue(evaluate(parse("a=b"), m))
        self.assertFalse(evaluate(parse("a=c"), m))
        self.assertTrue(evaluate(parse("a≠c"), m))
        self.assertTrue(evaluate(parse("∃x∃y x≠y"), m))
        self.assertFalse(evaluate(parse("∃x∃y x≠y"), Model(1)))
        self.assertTrue(evaluate(parse("∀x(Fx ↔ x=a)"), m))
        self.assertTrue(evaluate(parse("∀x(x=a ∨ x=c)"), m))

    def test_operations(self):
        m = Model(3, preds={"L": {(0, 1), (1, 2), (2, 0)}},
                  ops={"f": {(0,): 1, (1,): 2, (2,): 0},
                       "g": {(x, y): (x + y) % 3 for x in range(3) for y in range(3)}},
                  names={"a": 0})
        self.assertTrue(evaluate(parse("∀xL(xf(x))"), m))
        self.assertFalse(evaluate(parse("∃xL(f(x)x)"), m))
        self.assertTrue(evaluate(parse("f(f(f(a)))=a"), m))
        self.assertTrue(evaluate(parse("∀x g(xa)=x"), m))
        self.assertTrue(evaluate(parse("∀x∃y g(xy)=a"), m))
        self.assertFalse(evaluate(parse("∀x g(xx)=x"), m))
        self.assertTrue(evaluate(parse("L(ag(f(a)a))"), m))

    def test_free_variables_take_the_assignment(self):
        m = Model(2, preds={"F": {1}})
        self.assertTrue(evaluate(parse("Fx"), m, {"x": 1}))
        self.assertFalse(evaluate(parse("Fx"), m, {"x": 0}))
        self.assertTrue(evaluate(parse("∃xFx ∧ ∼Fy"), m, {"y": 0}))
        with self.assertRaises(ValueError):
            evaluate(parse("Fx"), m)
        with self.assertRaises(ValueError):
            evaluate(parse("Fx"), m, {"x": 5})

    def test_bad_models_are_refused(self):
        for bad in [lambda: Model(0), lambda: Model(2, preds={"F": {2}}),
                    lambda: Model(2, names={"a": 3}), lambda: Model(2, preds={"L": {(0, 1), (0,)}})]:
            with self.assertRaises(ValueError):
                bad()
        with self.assertRaises(ValueError):
            evaluate(parse("Ga"), Model(1, names={"a": 0}))       # G has no extension

    def test_agrees_with_the_independent_evaluator(self):
        rng = random.Random(7)
        for _ in range(300):
            f = random_formula(rng, 4)
            size = rng.randint(1, 3)
            m = {"size": size, "atoms": {"P": rng.random() < 0.5},
                 "names": {n: rng.randrange(size) for n in NAMES},
                 "preds": {p: {t for t in itertools.product(range(size), repeat=k) if rng.random() < 0.5}
                           for p, k in PREDS}, "ops": {}}
            self.assertEqual(evaluate(f, as_model(m)), truth(f, m), show(f))


class OperationTables(unittest.TestCase):
    def test_one_arity_for_each_operation(self):
        # gate-3i finding 2: an operation symbol has one number of places
        with self.assertRaises(ValueError):
            models.Model(1, ops={"a": {(0,): 0, (0, 0): 0}})
        self.assertEqual(models.Model(1, ops={"a": {(0,): 0}}).size, 1)


class Signatures(unittest.TestCase):
    def test_letters_and_places(self):
        sig = signature([parse("∀x(Fx → L(xa)) ∨ P"), parse("f(b)=a ∧ Q")])
        self.assertEqual(sig.atoms, ("P", "Q"))
        self.assertEqual(sig.preds, (("F", 1), ("L", 2)))
        self.assertEqual(sig.names, ("a", "b"))                 # b appears only inside f(b)
        self.assertEqual(sig.ops, (("f", 1),))

    def test_two_arities_are_an_error(self):
        with self.assertRaises(SignatureError) as cm:
            signature([parse("Fa"), parse("F(ab)")])
        self.assertIn("one term and with two terms", str(cm.exception))
        with self.assertRaises(SignatureError):
            signature(parse("f(a)=f(ab)"))
        with self.assertRaises(SignatureError):
            signature(parse("Fa ∧ Ga(b)"))                  # a as a name and as an operation

    def test_model_count(self):
        self.assertEqual(model_count(signature(parse("∀x(Fx → L(xa))")), 2), 2 ** 2 * 2 ** 4 * 2)
        self.assertEqual(model_count(signature(parse("f(a)=a")), 3), 3 * 3 ** 3)


class Describe(unittest.TestCase):
    def test_layout(self):
        m = Model(3, preds={"F": {0, 2}, "G": set(), "L": {(0, 1), (2, 2)}}, atoms={"P": True},
                  names={"a": 1}, ops={"f": {(0,): 1, (1,): 1, (2,): 0}})
        self.assertEqual(describe_model(m), "UD: {0, 1, 2}\nF: {0, 2}\nG: {}\nL: {(0,1), (2,2)}\n"
                                            "P: true\na: 1\nf: f(0)=1, f(1)=1, f(2)=0")

    def test_read_back(self):
        m = Model(2, preds={"F": {1}, "L": {(1, 0)}}, atoms={"P": False}, names={"a": 0, "b": 1})
        back = read_model(describe_model(m))
        self.assertEqual(back["size"], 2)
        self.assertEqual(back["preds"], {"F": {(1,)}, "L": {(1, 0)}})
        self.assertEqual(back["atoms"], {"P": False})
        self.assertEqual(back["names"], {"a": 0, "b": 1})


class Alpha(unittest.TestCase):
    def same(self, a, b):
        self.assertTrue(alpha_equal(parse(a), parse(b)), (a, b))
        self.assertTrue(alpha_equal(parse(b), parse(a)), (b, a))

    def differ(self, a, b):
        self.assertFalse(alpha_equal(parse(a), parse(b)), (a, b))
        self.assertFalse(alpha_equal(parse(b), parse(a)), (b, a))

    def test_renaming_bound_variables(self):
        self.same("∀x(Fx → Gx)", "∀y(Fy → Gy)")
        self.same("∀x∃yL(xy)", "∀y∃xL(yx)")
        self.same("∀x∃yL(xy)", "∀z∃wL(zw)")
        self.same("∀xFx ∧ ∃xGx", "∀yFy ∧ ∃zGz")
        self.same("∀x∀xFx", "∀y∀xFx")                        # the inner quantifier binds Fx
        self.same("∀x(Fx ∧ ∃yL(xy))", "∀y(Fy ∧ ∃xL(yx))")
        self.same("∀x f(x)=a", "∀z f(z)=a")
        self.same("P ∧ Fa", "P ∧ Fa")

    def test_not_alpha_equal(self):
        self.differ("∀x∃yL(xy)", "∀x∃yL(yx)")
        self.differ("∀x∃yL(xy)", "∃y∀xL(xy)")
        self.differ("∀x∀xFx", "∀x∀yFx")
        self.differ("∀x(Fx → Gx)", "∀x(Fx ∧ Gx)")
        self.differ("∀xFx", "∃xFx")
        self.differ("∀xFx", "∀xGx")
        self.differ("∀x∀yL(xy)", "∀x∀yL(xx)")
        self.differ("Fa", "Fb")
        self.differ("∀x(Fx → Gx)", "∀x(∼Gx → ∼Fx)")         # equivalent, but not the same sentence
        self.differ("∼∼Fa", "Fa")

    def test_free_variables_must_match(self):
        self.same("Fx ∧ ∀yGy", "Fx ∧ ∀zGz")
        self.differ("Fx", "Fy")
        self.differ("∀yL(xy)", "∀xL(xx)")                    # x free on one side, bound on the other
        self.assertEqual(free_variables(parse("∀x(Fx → Gy) ∨ L(zx)")), ["x", "y", "z"])
        self.assertEqual(free_variables(parse("∀x(Fx → ∃yL(xy))")), [])


class Chunks(unittest.TestCase):
    """find_difference evaluates the models of one size in chunks (models.CHUNK_BITS). Cutting the
    models differently must not change what an exhaustive search finds or says."""

    PAIRS = [("∀x(Fx → Gx)", "∀x(Fx ∧ Gx)"), ("∃x∀yL(xy)", "∀y∃xL(xy)"), ("∼∀xFx", "∃x∼Fx"),
             ("∃x∃y x≠y", "∀x∃y x=y"), ("∀xL(xf(x))", "∀xL(f(x)x)"), ("∀x∀yL(xy)", "∀y∀xL(xy)"),
             ("Fa ∧ a=b", "Fb ∧ b=a"), ("∃x(Fx → P)", "∀xFx → P"), ("∃xFx ∧ ∃xGx", "∃x(Fx ∧ Gx)")]

    def run_with(self, chunk_bits, x, y, **kw):
        with mock.patch.object(models, "CHUNK_BITS", chunk_bits):
            return find_difference(parse(x), parse(y), **kw)

    def test_every_model_search_does_not_depend_on_the_chunk_size(self):
        for x, y in self.PAIRS:
            whole = self.run_with(1 << 30, x, y, max_size=3, budget=1 << 22)
            for bits in (64, 128, 320, 1 << 12):
                self.assertEqual(self.run_with(bits, x, y, max_size=3, budget=1 << 22), whole, (x, y, bits))

    def test_a_difference_is_the_first_model_in_the_numbering(self):
        # the first model of the whole numbering, wherever the chunk borders fall
        a, b = parse("∃x(Fx ∧ Gx)"), parse("∃xFx ∧ ∃xGx")
        whole = self.run_with(1 << 30, "∃x(Fx ∧ Gx)", "∃xFx ∧ ∃xGx")
        for bits in (64, 128):
            self.assertEqual(self.run_with(bits, "∃x(Fx ∧ Gx)", "∃xFx ∧ ∃xGx")[0], whole[0])
        self.assertIsNotNone(whole[0])
        self.assertEqual(evaluate(a, whole[0].model), whole[0].a_true)
        self.assertNotEqual(evaluate(a, whole[0].model), evaluate(b, whole[0].model))

    def test_digit_windows_match_the_whole_masks(self):
        for stride, radix in [(1, 2), (2, 2), (3, 2), (4, 5), (7, 3), (16, 4), (64, 2), (100, 5)]:
            period = radix * stride
            width = period * 7
            for d in range(radix):
                whole = sum(1 << j for j in range(width) if j // stride % radix == d)
                for lo, w in [(0, width), (0, 1), (3, 64), (period - 1, 70), (width - 5, 5), (50, 200)]:
                    if lo + w <= width:
                        self.assertEqual(models._digit_window(d, stride, radix, lo, w),
                                         whole >> lo & (1 << w) - 1, (stride, radix, d, lo, w))

    def test_a_sampled_search_is_deterministic_in_chunks(self):
        a = parse("∀x(Fx ∧ Gx → ∃y(L(xy) ∧ M(ya))) ∧ (Hb ∨ ∼Hb)")
        b = parse("∀x(Fx → (Gx → ∃y(L(xy) ∧ M(ya)))) ∧ (Hb ∨ ∼Hb)")
        with mock.patch.object(models, "CHUNK_BITS", 1 << 12):
            first = find_difference(a, b, max_size=3, budget=1 << 15)
            self.assertEqual(first, find_difference(a, b, max_size=3, budget=1 << 15))
            self.assertEqual(first[1].sizes[-1].checked, 1 << 15)
            self.assertTrue(first[1].sizes[-1].sampled)


class Search(unittest.TestCase):
    def test_classic_non_equivalent_pairs(self):
        a, b = parse("∀x(Fx → Gx)"), parse("∀x(Fx ∧ Gx)")
        found, cov = find_difference(a, b)
        self.assertIsNotNone(found)
        self.assertNotEqual(evaluate(a, found.model), evaluate(b, found.model))
        self.assertEqual(found.a_true, evaluate(a, found.model))

        a, b = parse("∃x∀yL(xy)"), parse("∀y∃xL(xy)")
        found, _ = find_difference(a, b)
        self.assertIsNotNone(found)
        self.assertFalse(found.a_true)               # ∃x∀y entails ∀y∃x, so only the second is true
        self.assertTrue(evaluate(b, found.model))
        self.assertGreaterEqual(found.model.size, 2)

        for x, y in [("∀x(Fx ∨ Gx)", "∀xFx ∨ ∀xGx"), ("∃xFx ∧ ∃xGx", "∃x(Fx ∧ Gx)"),
                     ("∃x∃y x≠y", "∀x∃y x=y"), ("∃x∃y∃z(x≠y ∧ y≠z ∧ x≠z)", "(Fa ∧ ∼Fa) ∨ (P ∧ ∼P)"),
                     ("∀xL(xf(x))", "∀xL(f(x)x)"), ("Fa", "Fb"), ("∀x(Fx → P)", "∀xFx → P")]:
            found, _ = find_difference(parse(x), parse(y))
            self.assertIsNotNone(found, (x, y))

    def test_equivalent_pairs_get_none(self):
        for x, y in [("∼∀xFx", "∃x∼Fx"), ("∀x(Fx → Gx)", "∼∃x(Fx ∧ ∼Gx)"),
                     ("∼∃xFx", "∀x∼Fx"), ("∀x(Fx ∧ Gx)", "∀xFx ∧ ∀xGx"),
                     ("∃x(Fx → P)", "∀xFx → P"), ("∀x∀yL(xy)", "∀y∀xL(xy)"),
                     ("Fa ∧ a=b", "Fb ∧ b=a")]:
            found, cov = find_difference(parse(x), parse(y))
            self.assertIsNone(found, (x, y))
            self.assertIsInstance(cov, Coverage)
            self.assertEqual(cov.max_size, 3)
            self.assertEqual(cov.exhaustive_up_to, 3, (x, y, cov))
            self.assertIn("all", cov.describe())

    def test_a_sampled_search_is_deterministic_and_says_so(self):
        # 3 one-place and 2 two-place letters and 2 names: too many models with 3 members to try all
        a = parse("∀x(Fx ∧ Gx → ∃y(L(xy) ∧ M(ya))) ∧ (Hb ∨ ∼Hb)")
        b = parse("∀x(Fx → (Gx → ∃y(L(xy) ∧ M(ya)))) ∧ (Hb ∨ ∼Hb)")
        first = find_difference(a, b)
        self.assertEqual(first, find_difference(a, b))
        found, cov = first
        self.assertIsNone(found)
        self.assertEqual(cov.exhaustive_up_to, 2)
        last = cov.sizes[-1]
        self.assertTrue(last.sampled)
        self.assertFalse(last.exhaustive)
        self.assertLess(last.checked, last.total)
        self.assertIn("picked at random", cov.describe())

        # a difference that only shows with 3 members, under sampling: the same model every time
        many = parse("∃x∃y∃z(x≠y ∧ y≠z ∧ x≠z) ∧ (∀x∀y(L(xy) ∨ M(xy) ∨ Fx ∨ Gy ∨ Ha) ∨ ∼∀x∀y(L(xy) ∨ "
                     "M(xy) ∨ Fx ∨ Gy ∨ Ha)) ∧ (Fb ∨ ∼Fb)")
        none = parse("∀x∀y∀z(x=y ∨ y=z ∨ x=z) ∧ ∼∀x∀y∀z(x=y ∨ y=z ∨ x=z) ∧ (L(ab) ∨ ∼L(ab)) ∧ "
                     "(M(ab) ∨ ∼M(ab)) ∧ (Fa ∨ Ga ∨ Ha ∨ ∼Fa)")
        r1, r2 = find_difference(many, none), find_difference(many, none)
        self.assertIsNotNone(r1[0])
        self.assertTrue(r1[0].a_true)
        self.assertEqual(r1[0].model.size, 3)
        self.assertTrue(r1[1].sizes[-1].sampled)
        self.assertEqual(describe_model(r1[0].model), describe_model(r2[0].model))

    def test_open_formulas_are_refused(self):
        with self.assertRaises(ValueError):
            find_difference(parse("Fx"), parse("∀xFx"))

    def test_long_sentences_stay_fast(self):
        # seven nested quantifiers on both sides: the work cap keeps it quick and says what was skipped
        a = parse("∀x∀y∀z∀w∀v∀u∀t(L(xy) ∧ L(yz) ∧ L(zw) ∧ L(wv) ∧ M(vu) ∧ M(ut) → L(xt) ∨ Fa ∨ Gb)")
        b = parse("∼∃x∃y∃z∃w∃v∃u∃t(L(xy) ∧ L(yz) ∧ L(zw) ∧ L(wv) ∧ M(vu) ∧ M(ut) ∧ ∼(L(xt) ∨ Fa ∨ Gb))")
        start = time.perf_counter()
        found, cov = find_difference(a, b)
        self.assertLess(time.perf_counter() - start, 3.0)
        self.assertIsNone(found)
        # twelve nested quantifiers: size 3 is too much work and is skipped, and the coverage says so
        deep = "∀x∀y∀z∀w∀v∀u∀t∀s∀r∀q∀p∀o(" + " ∧ ".join(
            f"L({p}{q})" for p, q in zip("xyzwvutsrqp", "yzwvutsrqpo")) + " → Fa)"
        start = time.perf_counter()
        found, cov = find_difference(parse(deep), parse(deep + " ∨ (Fa ∧ ∼Fa)"))
        self.assertLess(time.perf_counter() - start, 3.0)
        self.assertIsNone(found)
        self.assertLess(cov.exhaustive_up_to, 3)
        self.assertNotIn("every model with 1 to 3", cov.describe())
        # a predicate with very many places: sizes it cannot handle are skipped, quickly, and said so
        many = "K(" + "x" * 60 + ")"
        start = time.perf_counter()
        found, cov = find_difference(parse("∀x" + many), parse("∃x" + many))
        self.assertLess(time.perf_counter() - start, 3.0)
        self.assertIsNone(found)
        self.assertEqual(cov.exhaustive_up_to, 1)
        self.assertIsNone(cov.sizes[1].total)
        self.assertIn("no models with 2 members", cov.describe())


class Soundness(unittest.TestCase):
    """Every difference the search reports is real (checked by the independent evaluator on the model
    read back from describe_model's text), and every 'no difference among all models up to size 2'
    is true of every model up to size 2 enumerated independently."""

    def test_random_pairs(self):
        self.check_random_pairs(ops=False, seed=245)

    def test_random_pairs_with_an_operation_symbol(self):
        self.check_random_pairs(ops=True, seed=246)

    def check_random_pairs(self, ops: bool, seed: int):
        rng = random.Random(seed)
        found_count = none_count = 0
        for i in range(160):
            a = random_formula(rng, 4, ops=ops)
            b = tweak(rng, a) if i % 2 else random_formula(rng, 4, ops=ops)
            self.assertEqual(free_variables(a) + free_variables(b), [])
            found, cov = find_difference(a, b)
            if found is not None:
                found_count += 1
                m = read_model(describe_model(found.model))
                # letters that occur in neither sentence are not in the model; give them anything
                m["atoms"].setdefault("P", False)
                for n in NAMES:
                    m["names"].setdefault(n, 0)
                for o in OPS:
                    m["ops"].setdefault(o, {(d,): 0 for d in range(m["size"])})
                va, vb = truth(a, m), truth(b, m)
                self.assertNotEqual(va, vb, (show(a), show(b), describe_model(found.model)))
                self.assertEqual(va, found.a_true)
            else:
                none_count += 1
                self.assertGreaterEqual(cov.exhaustive_up_to, 1)
                if cov.exhaustive_up_to >= 2 and none_count <= (4 if ops else 10):   # (slow: keep few)
                    for size in (1, 2):
                        for m in every_model(size, ATOMS, PREDS, NAMES, OPS if ops else ()):
                            self.assertEqual(truth(a, m), truth(b, m), (show(a), show(b), m))
        self.assertGreater(found_count, 40)
        self.assertGreater(none_count, 10)          # both outcomes were exercised


if __name__ == "__main__":
    unittest.main()
