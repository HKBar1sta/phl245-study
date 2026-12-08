"""The exact decision procedure for monadic sentences (models.decide_monadic and its two procedures),
checked against known equivalences, known non-equivalences and an independent brute force over every
ordinary model of 1 to 4 members."""
import itertools
import os
import random
import time
import unittest

from phl245.logic import models
from phl245.logic.models import (Model, decide_monadic, describe_model, evaluate, is_flat, is_monadic,
                                 signature)
from phl245.logic.syntax import (ALL, AND, IFF, IMP, OR, SOME, Atom, Bin, Name, Not, Pred, Quant, Var,
                                 parse, show)


# ----------------------------------------------------------------- an independent evaluator
#
# Written apart from models.evaluate: a formula is compiled once into a Python function of
# (model, assignment), where a model is (members, extensions, names, letters) with plain dicts.

def compile_formula(f):
    if isinstance(f, Atom):
        return lambda m, s: m[3][f.name]
    if isinstance(f, Pred):
        (t,) = f.args
        if isinstance(t, Var):
            return lambda m, s: s[t.name] in m[1][f.name]
        return lambda m, s: m[2][t.name] in m[1][f.name]
    if isinstance(f, Not):
        g = compile_formula(f.sub)
        return lambda m, s: not g(m, s)
    if isinstance(f, Bin):
        left, right = compile_formula(f.left), compile_formula(f.right)
        table = {AND: lambda p, q: p and q, OR: lambda p, q: p or q,
                 IMP: lambda p, q: (not p) or q, IFF: lambda p, q: p == q}[f.op]
        return lambda m, s: table(left(m, s), right(m, s))
    if isinstance(f, Quant):
        body, v = compile_formula(f.sub), f.var
        if f.q == ALL:
            return lambda m, s: all(body(m, {**s, v: d}) for d in range(m[0]))
        return lambda m, s: any(body(m, {**s, v: d}) for d in range(m[0]))
    raise TypeError(f)


def every_model(preds, names, letters, max_size=4):
    """Every ordinary model with 1 to max_size members over these letters."""
    for n in range(1, max_size + 1):
        members = range(n)
        subsets = [frozenset(c) for r in range(n + 1) for c in itertools.combinations(members, r)]
        for exts in itertools.product(subsets, repeat=len(preds)):
            for refs in itertools.product(members, repeat=len(names)):
                for vals in itertools.product((False, True), repeat=len(letters)):
                    yield (n, dict(zip(preds, exts)), dict(zip(names, refs)), dict(zip(letters, vals)))


def brute_equivalent(a, b):
    """(True, None) when a and b agree on every model of 1 to 4 members, else (False, a model)."""
    sig = signature([a, b])
    ca, cb = compile_formula(a), compile_formula(b)
    for m in every_model([p for p, _ in sig.preds], sig.names, sig.atoms):
        if ca(m, {}) != cb(m, {}):
            return False, m
    return True, None


def to_plain(model: Model):
    return (model.size, {p: {t[0] for t in ext} for p, ext in model.preds.items()}, dict(model.names),
            dict(model.atoms))


# ------------------------------------------------------------------ random monadic sentences

PREDS, NAMES, VARS = "FG", "ab", "xyz"


def random_formula(rng, depth, scope, letters):
    """A formula whose free variables are all in scope (a list)."""
    r = rng.random()
    if depth == 0 or r < 0.25:
        options = ["pred_name"] + (["pred_var"] * 3 if scope else []) + (["letter"] if letters else [])
        kind = rng.choice(options)
        if kind == "letter":
            return Atom(rng.choice(letters))
        term = Var(rng.choice(scope)) if kind == "pred_var" else Name(rng.choice(NAMES))
        return Pred(rng.choice(PREDS), (term,))
    if r < 0.4:
        return Not(random_formula(rng, depth - 1, scope, letters))
    if r < 0.75:
        return Bin(rng.choice([AND, OR, IMP, IFF]), random_formula(rng, depth - 1, scope, letters),
                   random_formula(rng, depth - 1, scope, letters))
    v = rng.choice(VARS)                       # may rebind a variable already in scope
    return Quant(rng.choice([ALL, SOME]), v, random_formula(rng, depth - 1, scope + [v], letters))


def rewrite(f, rng):
    """An equivalent formula (applies one law somewhere, at random)."""
    if rng.random() < 0.3 or isinstance(f, (Atom, Pred)):
        return rewrite_here(f, rng)
    if isinstance(f, Not):
        return Not(rewrite(f.sub, rng))
    if isinstance(f, Bin):
        if rng.random() < 0.5:
            return Bin(f.op, rewrite(f.left, rng), f.right)
        return Bin(f.op, f.left, rewrite(f.right, rng))
    return Quant(f.q, f.var, rewrite(f.sub, rng))


def rewrite_here(f, rng):
    if isinstance(f, Quant):
        other = SOME if f.q == ALL else ALL
        choice = rng.random()
        if choice < 0.4:
            return Not(Quant(other, f.var, Not(f.sub)))                   # quantifier negation
        if choice < 0.6 and isinstance(f.sub, Bin) and f.sub.op == (AND if f.q == ALL else OR):
            return Bin(f.sub.op, Quant(f.q, f.var, f.sub.left), Quant(f.q, f.var, f.sub.right))
        return Quant(f.q, f.var, Quant(f.q, f.var, f.sub))                # a vacuous quantifier
    if isinstance(f, Bin):
        if f.op in (AND, OR, IFF) and rng.random() < 0.5:
            return Bin(f.op, f.right, f.left)
        if f.op == IMP:
            return Bin(IMP, Not(f.right), Not(f.left)) if rng.random() < 0.5 else Bin(OR, Not(f.left), f.right)
        if f.op == AND:
            return Not(Bin(OR, Not(f.left), Not(f.right)))
        if f.op == OR:
            return Bin(IMP, Not(f.left), f.right)
    if isinstance(f, Not) and isinstance(f.sub, Not):
        return f.sub.sub
    return Not(Not(f))


def mutate(f, rng):
    """A small change that usually breaks equivalence."""
    if isinstance(f, Pred):
        return Pred("G" if f.name == "F" else "F", f.args) if rng.random() < 0.5 else Not(f)
    if isinstance(f, Atom):
        return Not(f)
    if isinstance(f, Not):
        return f.sub if rng.random() < 0.3 else Not(mutate(f.sub, rng))
    if isinstance(f, Bin):
        r = rng.random()
        if r < 0.2:
            return Bin(rng.choice([o for o in (AND, OR, IMP, IFF) if o != f.op]), f.left, f.right)
        if r < 0.6:
            return Bin(f.op, mutate(f.left, rng), f.right)
        return Bin(f.op, f.left, mutate(f.right, rng))
    if rng.random() < 0.3:
        return Quant(SOME if f.q == ALL else ALL, f.var, f.sub)
    return Quant(f.q, f.var, mutate(f.sub, rng))


def nested_formula(rng, letters):
    """Q1 x (A ∘ Q2 y B) with B in the scope of both x and y, so usually not flat."""
    x, y = rng.choice(VARS), rng.choice(VARS)
    inner_scope = [x, y] if x != y else [x]
    inner = Quant(rng.choice([ALL, SOME]), y, random_formula(rng, 2, inner_scope, letters))
    if rng.random() < 0.3:
        body = inner
    else:
        side = random_formula(rng, 1, [x], letters)
        op = rng.choice([AND, OR, IMP, IFF])
        body = Bin(op, side, inner) if rng.random() < 0.5 else Bin(op, inner, side)
    return Quant(rng.choice([ALL, SOME]), x, body)


def random_pair(rng):
    letters = ["P"] if rng.random() < 0.4 else []
    if rng.random() < 0.35:
        f = nested_formula(rng, letters)
    else:
        f = random_formula(rng, rng.choice([2, 3, 4]), [], letters)
    kind = rng.random()
    if kind < 0.45:
        g = f
        for _ in range(rng.choice([1, 2, 3])):
            g = rewrite(g, rng)
    elif kind < 0.8:
        g = mutate(rewrite(f, rng), rng)
    else:
        g = random_formula(rng, rng.choice([2, 3]), [], letters)
    return f, g


PAIRS = int(os.environ.get("PHL245_MONADIC_PAIRS", "1000"))


class CrossValidation(unittest.TestCase):
    """decide_monadic and each of its two procedures against brute force over every model with 1 to 4
    members (with at most 2 predicate letters there are at most 4 types, so 4 members suffice)."""

    def test_random_pairs_agree_with_brute_force(self):
        rng = random.Random(2450)
        counts = {"equivalent": 0, "different": 0, "flat pairs": 0, "non-flat pairs": 0,
                  "non-flat equivalent": 0, "non-flat different": 0, "with names": 0,
                  "with a sentence letter": 0}
        for n in range(PAIRS):
            a, b = random_pair(rng)
            self.assertTrue(is_monadic(a) and is_monadic(b))
            same, witness = brute_equivalent(a, b)
            sig = signature([a, b])
            preds, names, atoms = [p for p, _ in sig.preds], list(sig.names), list(sig.atoms)
            self.assertLessEqual(len(preds), 2)
            counts["equivalent" if same else "different"] += 1
            counts["flat pairs" if is_flat(a) and is_flat(b) else "non-flat pairs"] += 1
            if not (is_flat(a) and is_flat(b)):
                counts["non-flat equivalent" if same else "non-flat different"] += 1
            counts["with names"] += bool(names)
            counts["with a sentence letter"] += bool(atoms)
            where = f"pair {n}: {show(a)}  |  {show(b)}"
            results = [("decide_monadic", decide_monadic(a, b)),
                       ("type sets", models._decide_types(a, b, preds, names, atoms,
                                                          models.MONADIC_LIMIT, models.MONADIC_WORK))]
            if is_flat(a) and is_flat(b):
                results.append(("profiles", models._decide_flat(a, b, preds, names, atoms,
                                                                models.MONADIC_LIMIT, models.MONADIC_WORK)))
            for label, r in results:
                self.assertEqual(r.verdict, "equivalent" if same else "different", f"{label}, {where}")
                if r.verdict == "different":
                    model = r.info.model
                    ca, cb = compile_formula(a), compile_formula(b)
                    plain = to_plain(model)
                    self.assertNotEqual(ca(plain, {}), cb(plain, {}), f"{label}, {where}")
                    self.assertEqual(evaluate(a, model), r.info.a_true)
                    self.assertNotEqual(evaluate(b, model), r.info.a_true)
        # a good share of each kind, so that both directions are really tested
        self.assertGreater(counts["equivalent"], PAIRS // 5, counts)
        self.assertGreater(counts["different"], PAIRS // 5, counts)
        self.assertGreater(counts["non-flat equivalent"], PAIRS // 25, counts)
        self.assertGreater(counts["non-flat different"], PAIRS // 25, counts)
        print(f"\n[monadic cross-validation] {PAIRS} pairs: {counts}")


# ------------------------------------------------------------------------ known results

def decide(x, y):
    return decide_monadic(parse(x), parse(y))


class KnownEquivalences(unittest.TestCase):
    CASES = [
        ("∼∀xFx", "∃x∼Fx"), ("∼∃xFx", "∀x∼Fx"), ("∼∀x(Fx → Gx)", "∃x(Fx ∧ ∼Gx)"),
        ("∼∃x(Fx ∧ Gx)", "∀x(Fx → ∼Gx)"),
        ("∀x(Fx → Gx)", "∀x(∼Gx → ∼Fx)"),                                  # contraposition
        ("∀x(Fx ∧ Gx → Hx)", "∀x(Fx → (Gx → Hx))"),                       # exportation
        ("∀x(Fx ∧ Gx)", "∀xFx ∧ ∀xGx"), ("∃x(Fx ∨ Gx)", "∃xFx ∨ ∃xGx"),    # distribution
        ("∀x(Fx → P)", "∃xFx → P"), ("∀x(P → Fx)", "P → ∀xFx"), ("∃x(Fx → P)", "∀xFx → P"),
        ("∃x(P ∧ Fx)", "P ∧ ∃xFx"), ("∀x(P ∨ Fx)", "P ∨ ∀xFx"),
        ("∀x(Fx → ∃yGy)", "∃xFx → ∃yGy"),                                 # a closed subformula
        ("∃x(∀yGy → Fx)", "∀yGy → ∃xFx"),
        ("∀xP", "P"), ("∃xP", "P"), ("∀x∀xFx", "∀xFx"), ("∀xFa", "Fa"),   # vacuous quantifiers
        ("∀x(Fx → Gx)", "∀y(Fy → Gy)"), ("∀x(Fx ∧ ∃xGx)", "∀y(Fy ∧ ∃zGz)"),   # renamed and reused
        ("∀x∃y(Fx ∧ Gy)", "∀xFx ∧ ∃yGy"), ("∃x∀y(Fx ∨ Gy)", "∃xFx ∨ ∀yGy"),  # nested
        ("∀x∀y(Fx → Gy)", "∃xFx → ∀yGy"),
        ("Fa → ∃xFx", "Fa ∨ ∼Fa"), ("∀xFx → Fa", "P ∨ ∼P"),               # valid, with names
        ("Fa ∧ ∀x(Fx → Gx)", "Fa ∧ Ga ∧ ∀x(Fx → Gx)"),
        ("∃x(Fx ∧ Gx) ∧ ∼∀x(Gx → Fx)", "∃x(Fx ∧ Gx) ∧ ∃x(Gx ∧ ∼Fx)"),
    ]

    def test_equivalent(self):
        for x, y in self.CASES:
            with self.subTest(x=x, y=y):
                r = decide(x, y)
                self.assertEqual(r.verdict, "equivalent", r.info)
                self.assertEqual(decide(y, x).verdict, "equivalent")

    def test_both_procedures_where_they_apply(self):
        for x, y in self.CASES:
            a, b = parse(x), parse(y)
            sig = signature([a, b])
            preds, names, atoms = [p for p, _ in sig.preds], list(sig.names), list(sig.atoms)
            with self.subTest(x=x, y=y):
                self.assertEqual(models._decide_types(a, b, preds, names, atoms, models.MONADIC_LIMIT,
                                                      models.MONADIC_WORK).verdict, "equivalent")
                if is_flat(a) and is_flat(b):
                    self.assertEqual(models._decide_flat(a, b, preds, names, atoms, models.MONADIC_LIMIT,
                                                         models.MONADIC_WORK).verdict, "equivalent")


class KnownDifferences(unittest.TestCase):
    def assertDifferent(self, x, y):
        a, b = parse(x), parse(y)
        r = decide_monadic(a, b)
        self.assertEqual(r.verdict, "different", (x, y))
        model = r.info.model
        self.assertIsInstance(model, Model)
        self.assertEqual(evaluate(a, model), r.info.a_true)
        self.assertNotEqual(evaluate(b, model), r.info.a_true)
        self.assertTrue(describe_model(model).startswith("UD: {"))
        return model

    def test_classic_non_equivalences(self):
        self.assertDifferent("∀x(Fx ∨ Gx)", "∀xFx ∨ ∀xGx")
        self.assertDifferent("∃xFx ∧ ∃xGx", "∃x(Fx ∧ Gx)")
        self.assertDifferent("∀xFx", "Fa")
        self.assertDifferent("∀x(Fx ↔ P)", "∀xFx ↔ P")
        self.assertDifferent("∃x(Fx ↔ Gx)", "∃x(Fx → Gx) ∧ ∃x(Gx → Fx)")
        self.assertDifferent("∀x((Fx → Gx) ↔ ∃yGy)", "∀x(Fx → Gx) ↔ ∃yGy")   # the unit 5 warning

    def test_first_witness_for_conditional_vs_conjunction_has_no_F(self):
        # ∀x(Fx → Gx) and ∃x(Fx ∧ Gx) also differ where F={0,1} and G={0}; this checks only that the
        # witness the procedure returns (the smallest) is the one-member model with no F
        model = self.assertDifferent("∀x(Fx → Gx)", "∃x(Fx ∧ Gx)")
        self.assertEqual(model.size, 1)
        self.assertEqual(model.preds["F"], frozenset())

    def test_difference_only_with_no_F(self):
        # ∀x(Fx → Gx) and ∀x(Fx → Gx) ∧ ∃xFx differ exactly when nothing is F: checked against every
        # model of 1 to 3 members, and the witness has an empty F
        x, y = "∀x(Fx → Gx)", "∀x(Fx → Gx) ∧ ∃xFx"
        a, b = parse(x), parse(y)
        ca, cb = compile_formula(a), compile_formula(b)
        for n, ext, names, letters in every_model(["F", "G"], [], [], max_size=3):
            m = (n, ext, names, letters)
            self.assertEqual(ca(m, {}) != cb(m, {}), not ext["F"], (n, ext))
        model = self.assertDifferent(x, y)
        self.assertEqual(model.preds["F"], frozenset())

    def test_names_types(self):
        model = self.assertDifferent("Fa ∧ Gb", "Fb ∧ Ga")
        self.assertNotEqual(model.names["a"], model.names["b"])
        self.assertDifferent("Fa ∧ ∃x(Fx ∧ Gx)", "Fa ∧ Ga")
        self.assertDifferent("∀x(Fx → Gx) ∧ Fa", "∀x(Fx → Gx) ∧ Fb")

    def test_needs_a_large_universe(self):
        # true only when all eight types of F, G, H are realised: more members than the old search tried
        types = []
        for bits in itertools.product([True, False], repeat=3):
            parts = [(p + "x") if keep else ("∼" + p + "x") for p, keep in zip("FGH", bits)]
            types.append("∃x(" + " ∧ ".join(parts) + ")")
        model = self.assertDifferent(" ∧ ".join(types), "∼(P ∧ ∼P) ∧ " + " ∧ ".join(types[:-1]) + " ∧ ∀xFx")
        self.assertEqual(model.size, 8)


class Fragment(unittest.TestCase):
    def test_is_monadic(self):
        for text in ["∀x(Fx → Gx)", "Fa ∧ P", "∃x∀y(Fx ∨ Gy)", "P", "Fx"]:
            self.assertTrue(is_monadic(parse(text)), text)
        for text in ["∀xL(xa)", "a = b", "∀x(Fx → x = a)", "Ff(a)", "∃xF(xx)"]:
            self.assertFalse(is_monadic(parse(text)), text)

    def test_is_flat(self):
        self.assertTrue(is_flat(parse("∀x(Fx → ∃yGy) ∧ Fa")))
        self.assertFalse(is_flat(parse("∀x∃y(Fx ∧ Gy)")))
        self.assertFalse(is_flat(parse("∀xL(xa)")))

    def test_refuses_what_is_outside(self):
        with self.assertRaises(ValueError):
            decide("∀xL(xa)", "∀xL(xa)")
        with self.assertRaises(ValueError):
            decide("Fx", "Fx")
        with self.assertRaises(ValueError):
            decide("∃x x = a", "P ∨ ∼P")

    def test_too_big(self):
        # five predicate letters with nested quantifiers: not flat, and too many type sets
        x = "∀x∃y(Ax ∧ By → Cx ∨ Dy ∨ Ex)"
        r = decide(x, "∀x∃y(Ax ∧ By → (Cx ∨ Dy) ∨ Ex)")
        self.assertEqual(r.verdict, "too_big")
        self.assertIn("reason", r.info)
        # a small limit makes even a small question too big
        self.assertEqual(decide_monadic(parse("∀xFx"), parse("∼∃x∼Fx"), limit=2).verdict, "too_big")

    def test_deterministic_and_fast(self):
        pairs = [("∀x(Bx ∧ Dx ∧ Fx → (Gx → Hx))", "∀x(Bx → (Dx → (Fx → (Gx → Hx))))"),
                 ("∀x∃y(Fx ∧ Gy → Hx ∨ Iy) ∧ Fa", "∀x∃y(Fx ∧ Gy → Hx ∨ Iy) ∧ Fa ∧ (Fa ∨ Fa)"),
                 ("∀x∃y(Fx ∧ Gy → Hx ∨ Iy) ∧ P", "∃y∀x(Fx ∧ Gy → Hx ∨ Iy) ∧ P"),
                 ("∀x(Cx ∨ Dx → Bx ∧ (Ax ↔ Fx ∧ Ex))",
                  "∀x(Cx ∨ Dx → Bx) ∧ ∀x(Cx ∨ Dx → (Ax ↔ Fx ∧ Ex))")]
        for x, y in pairs:
            start = time.perf_counter()
            first = decide(x, y)
            self.assertLess(time.perf_counter() - start, 1.0, x)
            second = decide(x, y)
            self.assertEqual(first.verdict, second.verdict)
            if first.verdict == "different":
                self.assertEqual(first.info, second.info)


if __name__ == "__main__":
    unittest.main()
