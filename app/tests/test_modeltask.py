"""The Unit 9 model tasks (phl245/logic/modeltask.py): per-sentence feedback with witnesses, and what the
app says about whether a model exists. The app must never claim more than it established: a model is
reported only when one was found (and it is then checked to do the job), "valid" or "inconsistent" only
when decided exactly (monadic sentences), and otherwise the search bound and "not a proof"."""
import random
import time
import unittest

from phl245.logic.models import Model, decide_monadic, is_monadic, signature
from phl245.logic.modeltask import (Task, check_model, explain, find_model, own_task, quantifier_note,
                                    search_size, targets)
from phl245.logic.syntax import AND, IFF, IMP, OR, Bin, Not, ParseError, parse
from tests.test_models import every_model, truth


def task(kind, *sentences, conclusion=None, ud=None):
    return Task(kind, tuple(parse(s) for s in sentences), parse(conclusion) if conclusion else None, ud)


class Feedback(unittest.TestCase):
    M = Model(2, {"F": {0, 1}, "G": {0}, "L": {(0, 1)}}, {}, {"a": 1})

    def test_false_universal_names_the_member_that_fails(self):
        note = explain(parse("∀x(Fx → Gx)"), self.M)
        self.assertIn("fails for x = 1", note)
        self.assertIn("F1 → G1 is false", note)

    def test_true_existential_names_a_witness(self):
        note = explain(parse("∃x(Fx ∧ Gx)"), self.M)
        self.assertIn("x = 0 is a witness", note)
        self.assertIn("F0 ∧ G0 is true", note)

    def test_nested_and_negated(self):
        note = explain(parse("∼∀x∃yL(xy)"), self.M)       # 1 L's nothing
        self.assertIn("fails for x = 1", note)
        self.assertIn("∃yL(1y) is false", note)
        self.assertIn("x = 0 is a witness, since L(0a) is true", explain(parse("∃xL(xa)"), self.M))

    def test_true_universal_and_false_existential_need_no_witness(self):
        self.assertIn("holds for every member", explain(parse("∀xFx"), self.M))
        self.assertIn("no member of the UD makes it true", explain(parse("∃x(Gx ∧ ∼Fx)"), self.M))

    def test_binary_sentence_gives_both_sides(self):
        note = explain(parse("∃xGx → ∀xGx"), self.M)
        self.assertIn("left side", note)
        self.assertIn("x = 0 is a witness", note)
        self.assertIn("fails for x = 1", note)
        note = explain(parse("Fa ∧ ∼∀xGx"), self.M)
        self.assertIn("Fa is true", note)
        self.assertIn("∼∀xGx is true", note)

    def test_atomic_sentence_needs_nothing_more(self):
        self.assertEqual(explain(parse("Fa"), self.M), "")

    def test_witness_note_for_each_member(self):
        q = parse("∃x(Fx ∧ ∼Gx)")
        self.assertIn("x = 1", quantifier_note(q, self.M))


class Checking(unittest.TestCase):
    def test_invalidity_success_and_failure(self):
        t = task("invalid", "∃xGx", "∀x(Gx → Hx)", conclusion="∀xHx")
        ok = check_model(t, Model(2, {"G": {0}, "H": {0}}))
        self.assertTrue(ok.ok)
        self.assertIn("invalid", ok.verdict)
        self.assertEqual([r.value for r in ok.lines], [True, True, False])
        self.assertTrue(all("✓ as needed" in r.text() for r in ok.lines))
        bad = check_model(t, Model(2, {"G": {0, 1}, "H": {0}}))     # Logic 2010 read-out T.F.∴F
        self.assertFalse(bad.ok)
        self.assertEqual([r.value for r in bad.lines], [True, False, False])
        self.assertEqual(bad.lines[1].label, "Premise 2")
        self.assertIn("✗ (it must be true)", bad.lines[1].text())
        self.assertIn("fails for x = 1", bad.lines[1].text())

    def test_consistency_and_make_true(self):
        t = task("consistent", "∃xFx", "∃x∼Fx")
        self.assertTrue(check_model(t, Model(2, {"F": {0}})).ok)
        self.assertFalse(check_model(t, Model(1, {"F": {0}})).ok)
        one = task("consistent", "∀x(Fx ∧ ∃y(∼By ↔ Gx))")
        r = check_model(one, Model(2, {"F": {0, 1}, "B": set(), "G": {0, 1}}))
        self.assertTrue(r.ok)
        self.assertIn("not a contradiction", r.verdict)
        self.assertEqual(r.lines[0].label, "The sentence")


class Existence(unittest.TestCase):
    def test_monadic_valid_is_said_to_be_valid(self):
        e = find_model(task("invalid", "∀x(Fx → Gx)", "Fa", conclusion="Ga"))
        self.assertEqual(e.status, "none")
        self.assertIsNone(e.model)
        self.assertIn("This argument is valid", e.message)
        self.assertIn("decided this exactly", e.message)

    def test_monadic_invalid_comes_with_a_model_that_works(self):
        t = task("invalid", "∀x(Fx → Gx)", "Ga", conclusion="Fa")
        e = find_model(t)
        self.assertEqual(e.status, "found")
        self.assertTrue(check_model(t, e.model).ok)

    def test_monadic_inconsistent_and_contradiction(self):
        e = find_model(task("consistent", "∀xFx", "∃x∼Fx"))
        self.assertEqual(e.status, "none")
        self.assertIn("inconsistent", e.message)
        e = find_model(task("consistent", "∃x(Fx ∧ ∼Fx)"))
        self.assertEqual(e.status, "none")
        self.assertIn("contradiction", e.message)

    def test_many_place_valid_is_never_called_valid(self):
        e = find_model(task("invalid", "∃y∀xL(xy)", conclusion="∀x∃yL(xy)"))
        self.assertEqual(e.status, "unknown")
        self.assertIsNone(e.model)
        self.assertIn("not a proof", e.message)
        self.assertNotIn("is valid", e.message)
        self.assertIn("3 members", e.message)

    def test_a_countermodel_beyond_the_search_is_not_claimed(self):
        at_most_three = "∀x∀y∀z∀w(x=y ∨ x=z ∨ x=w ∨ y=z ∨ y=w ∨ z=w)"
        e = find_model(task("invalid", conclusion=at_most_three))
        self.assertEqual(e.status, "unknown")
        self.assertIn("not a proof", e.message)
        self.assertNotIn("found a", e.message)
        e = find_model(task("invalid", conclusion=at_most_three, ud=4))   # its own size widens the search
        self.assertEqual(e.status, "found")
        self.assertEqual(e.model.size, 4)

    def test_many_place_inconsistent_is_never_called_inconsistent(self):
        e = find_model(task("consistent", "∀x∃yL(xy)", "∀x∀y∼L(xy)"))
        self.assertEqual(e.status, "unknown")
        self.assertNotIn("inconsistent", e.message)
        self.assertIn("not a proof", e.message)

    def test_targets(self):
        t = task("invalid", "Fa", "Ga", conclusion="Ha")
        target, contrast, want = targets(t)
        self.assertEqual((target, want), (parse("Fa ∧ Ga → Ha"), False))
        self.assertEqual(contrast, parse("Ha → Ha"))
        self.assertEqual(targets(task("invalid", conclusion="Ha"))[0], parse("Ha"))
        t = task("consistent", "Fa", "Ga")
        self.assertEqual(targets(t)[:2], (parse("Fa ∧ Ga"), parse("∼(Fa → Fa)")))
        self.assertEqual(search_size(task("consistent", "Fa", ud=4)), 4)
        self.assertEqual(search_size(task("consistent", "Fa")), 3)

    def test_random_claims_are_backed_by_brute_force(self):
        """For random small problems: 'found' comes with a model that does the job; 'none' (monadic only)
        means no model of 1 to 3 members does it, by brute force with an independent evaluator;
        'unknown' happens only outside the monadic fragment, and then no model of 1 or 2 members does
        it either (the search covered them all)."""
        rng = random.Random(77)
        letters = [("F", 1), ("G", 1), ("L", 2)]
        counts = {"found": 0, "none": 0, "unknown": 0}
        for i in range(160):
            monadic = i % 2 == 0
            pool = letters[:2] if monadic else letters
            sentences = [_random_sentence(rng, pool, 3) for _ in range(rng.randint(1, 3))]
            kind = "invalid" if i % 4 < 2 else "consistent"
            t = (Task(kind, tuple(sentences[:-1]), sentences[-1], None) if kind == "invalid"
                 else Task(kind, tuple(sentences), None, None))
            e = find_model(t)
            counts[e.status] += 1
            if e.status == "found":
                self.assertTrue(check_model(t, e.model).ok)
                continue
            self.assertIsNone(e.model)
            if e.status == "none":
                self.assertTrue(all(is_monadic(f) for f in t.sentences))
                sizes = (1, 2, 3)
            else:
                self.assertFalse(all(is_monadic(f) for f in t.sentences) and
                                 decide_monadic(*targets(t)[:2]).verdict != "too_big")
                self.assertIn("not a proof", e.message)
                sizes = (1, 2)
            sig = signature(t.sentences)
            for n in sizes:
                for m in every_model(n, list(sig.atoms), list(sig.preds), list(sig.names)):
                    values = [truth(f, m) for f in t.sentences]
                    if kind == "invalid":
                        self.assertFalse(all(values[:-1]) and not values[-1])
                    else:
                        self.assertFalse(all(values))
        self.assertTrue(all(counts.values()), counts)


def _random_sentence(rng, letters, depth, bound=()):
    from phl245.logic.syntax import ALL, SOME, Name, Pred, Quant, Var
    if depth == 0 or rng.random() < 0.3:
        p, k = rng.choice(letters)
        pool = [Var(v) for v in bound] or [Name("a")]
        return Pred(p, tuple(rng.choice(pool) for _ in range(k)))
    r = rng.random()
    if r < 0.2:
        return Not(_random_sentence(rng, letters, depth - 1, bound))
    if r < 0.6:
        v = "xyz"[len(bound) % 3]
        return Quant(rng.choice((ALL, SOME)), v, _random_sentence(rng, letters, depth - 1, bound + (v,)))
    return Bin(rng.choice((AND, OR, IMP, IFF)), _random_sentence(rng, letters, depth - 1, bound),
               _random_sentence(rng, letters, depth - 1, bound))


class OwnSentences(unittest.TestCase):
    def test_kinds(self):
        self.assertEqual(own_task("invalid", "∀x(Fx → Gx), Ga ∴ Fa").kind, "invalid")
        self.assertEqual(len(own_task("consistent", "∃xFx, ∃x∼Fx").premises), 2)
        t = own_task("expansion", "∀x∃yL(xy)", ud=2)
        self.assertEqual((t.kind, t.ud), ("expansion", 2))

    def test_refusals(self):
        cases = [("invalid", "∃xFx, ∃xGx", None, "needs ∴"),
                 ("consistent", "Fa ∴ Ga", None, "take out the ∴"),
                 ("consistent", "∀xL(xy)", None, "free"),
                 ("consistent", "Fa(b)", None, "operation"),
                 ("consistent", ", ".join(["Fa"] * 7), None, "at most 6"),
                 ("consistent", "Fa, Fab", None, "brackets"),
                 ("consistent", "Fa, L(aa) ∧ La", None, "used with"),
                 ("expansion", "∀xFx", 4, "UD of 1 to 3"),
                 ("expansion", "∀x∀y∀z(L(xy) ∨ L(yz) ∨ L(zx))", 3, "symbols")]
        for kind, text, ud, words in cases:
            with self.assertRaises((ValueError, ParseError)) as cm:
                own_task(kind, text, ud)
            message = getattr(cm.exception, "message", str(cm.exception))
            self.assertIn(words, message, (text, message))
        with self.assertRaises(ParseError):
            own_task("consistent", "F0")                  # numerals only in expansions


class Timing(unittest.TestCase):
    """The page runs these when a student checks a model or asks for one: they must answer quickly."""

    def test_hard_own_problems_answer_quickly(self):
        cases = [
            task("invalid", "∀x∃y(L(xy) ∧ ∼M(yx))", "∀x∀y∀z(L(xy) ∧ L(yz) → L(xz))", "∃x∀yM(xy)",
                 conclusion="∃x∃y(L(xy) ∧ L(yx) ∧ M(xx))"),
            task("consistent", "∀x∃y∃z(L(xy) ∧ L(yz) ∧ ∼L(xz))", "∀x∼L(xx)", "∀x∀y(L(xy) → ∼L(yx))",
                 "∃x∀y(x=y ∨ L(xy))"),
            task("invalid", "∀x(Fx ∨ Gx ∨ Hx ∨ Ix ∨ Jx)", "∃x(Fx ∧ Gx ∧ ∼Hx)", "∀x(Ix → ∃y(Jy ∧ Ky))",
                 conclusion="∃x(Kx ∧ Fx)"),
            task("invalid", conclusion="∀x∀y∀z∀w(x=y ∨ x=z ∨ x=w ∨ y=z ∨ y=w ∨ z=w)", ud=4),
        ]
        for t in cases:
            start = time.perf_counter()
            e = find_model(t)
            took = time.perf_counter() - start
            self.assertLess(took, 3.0, (t, e.status, took))
            if e.model is not None:
                check_model(t, e.model)


if __name__ == "__main__":
    unittest.main()
