"""Truth-functional expansion (phl245/logic/tfe.py) and the parser's expansion mode.

The expansion is checked against brute force: for many random sentences and models, the expansion's
truth value under the atomic values the model gives (evaluate() with the numerals as names, and an
independent substitution evaluator from test_models) equals the sentence's own value in that model."""
import json
import os
import random
import time
import unittest

from phl245.logic.models import evaluate
from phl245.logic.syntax import (MAX_SYMBOLS, ParseError, Name, Pred, Quant, Var, parse, show,
                                 subformulas)
from phl245.logic.tfe import (MAX_ATOMS, ExpansionTooLarge, compare, expand, expansion_steps,
                              expansion_text, grade_expansion, instantiate, quantifier_depth, typable,
                              with_numerals)
from tests.test_models import as_model, every_model, random_formula, truth

FIXTURE = os.path.join(os.path.dirname(__file__), "fixtures", "board_models.json")


def norm(text: str) -> str:
    return text.replace(" ", "").replace("~", "∼")


class Parser(unittest.TestCase):
    def test_normal_parser_still_rejects_numerals(self):
        for text in ["F0", "G(01)", "0=1", "F0 ∧ F1", "∀xL(x0)"]:
            with self.assertRaises(ParseError) as cm:
                parse(text)
            self.assertRegex(cm.exception.message, r"'[01]' is not a symbol of the language")

    def test_numerals_are_names(self):
        self.assertEqual(parse("F0", numerals=True), Pred("F", (Name("0"),)))
        self.assertEqual(parse("G(01)", numerals=True), Pred("G", (Name("0"), Name("1"))))
        self.assertEqual(parse("L(0y)", numerals=True), Pred("L", (Name("0"), Var("y"))))
        self.assertEqual(show(parse("∼0=1 ∧ M(a2)", numerals=True)), "∼0=1 ∧ M(a2)")

    def test_numerals_follow_the_same_rules(self):
        for text, words in [("F01", "must be written with its terms in brackets"),
                            ("P0", "P is a sentence letter"),
                            ("F(0)", "one-place predicate takes its term with no parentheses"),
                            ("(F0)", "parentheses go only around"),
                            ("F0 ∧ G0 ∨ H0", "mixed")]:
            with self.assertRaises(ParseError) as cm:
                parse(text, numerals=True)
            self.assertIn(words, cm.exception.message, text)


class Layout(unittest.TestCase):
    """Every expansion line on the Unit 9 boards comes out character for character (spaces and the
    slide's ASCII tilde aside), and reads back to the same formula."""

    def test_board_expansions(self):
        with open(FIXTURE, encoding="utf-8") as fh:
            boards = json.load(fh)["expansions"]
        self.assertGreaterEqual(len(boards), 17)
        for b in boards:
            f = parse(b["sentence"])
            text = expansion_text(f, b["ud"])
            self.assertEqual(norm(text), norm(b["final"]), b["id"])
            self.assertEqual(parse(text, numerals=True), expand(f, b["ud"]), b["id"])
            steps = expansion_steps(f, b["ud"])
            self.assertEqual(steps[-1], text)
            for step in b["steps"]:          # the board's intermediate lines are the app's steps too
                self.assertIn(norm(step), [norm(s) for s in steps], b["id"])

    def test_layout_rules(self):
        cases = [
            ("∀x(Fx ∧ ∀yL(xy))", 2, "(F0 ∧ (L(00) ∧ L(01))) ∧ (F1 ∧ (L(10) ∧ L(11)))"),
            ("∀xFx ∧ Ga", 2, "(F0 ∧ F1) ∧ Ga"),
            ("Ga ∧ ∀xFx", 2, "Ga ∧ (F0 ∧ F1)"),
            ("∼∃xFx", 2, "∼(F0 ∨ F1)"),
            ("∀xFx → ∃xGx", 2, "F0 ∧ F1 → G0 ∨ G1"),
            ("∀x(Fx → Gx) ↔ P", 1, "(F0 → G0) ↔ P"),
            ("∃x∼Fx", 3, "∼F0 ∨ ∼F1 ∨ ∼F2"),
            ("Fa ∧ Gb ∧ ∃xHx", 2, "Fa ∧ Gb ∧ (H0 ∨ H1)"),
            ("∃x∃y(Fx ∧ x≠y)", 2, "((F0 ∧ ∼0=0) ∨ (F0 ∧ ∼0=1)) ∨ ((F1 ∧ ∼1=0) ∨ (F1 ∧ ∼1=1))"),
        ]
        for sentence, n, want in cases:
            f = parse(sentence)
            text = expansion_text(f, n)
            self.assertEqual(text, want, sentence)
            self.assertEqual(parse(text, numerals=True), expand(f, n), sentence)

    def test_vacuous_quantifiers_follow_the_mechanical_rule(self):
        self.assertEqual(expansion_text(parse("∀xP"), 2), "P ∧ P")
        self.assertEqual(expansion_text(parse("∃x∀yFx"), 2), "(F0 ∧ F0) ∨ (F1 ∧ F1)")
        self.assertEqual(grade_expansion(parse("∀xP"), 2, "P").verdict, "correct")

    def test_an_inner_quantifier_on_the_same_variable_keeps_its_own(self):
        f = parse("∀x(Fx ∧ ∃xGx)")
        self.assertEqual(expansion_text(f, 2), "(F0 ∧ (G0 ∨ G1)) ∧ (F1 ∧ (G0 ∨ G1))")
        self.assertEqual(instantiate(f.sub, "x", 1), parse("F1 ∧ ∃xGx", numerals=True))

    def test_many_place_and_three_members(self):
        text = expansion_text(parse("∀x∃y∀zM(xyz)"), 2)
        self.assertEqual(text.count("M("), 8)
        self.assertEqual(expansion_text(parse("∃y∀xN(xy)"), 3),
                         "(N(00) ∧ N(10) ∧ N(20)) ∨ (N(01) ∧ N(11) ∧ N(21)) ∨ (N(02) ∧ N(12) ∧ N(22))")

    def test_one_member(self):
        self.assertEqual(expansion_text(parse("∀x∃yL(xy)"), 1), "L(00)")

    def test_steps(self):
        self.assertEqual(expansion_steps(parse("Fa"), 2), ["Fa"])
        self.assertEqual(quantifier_depth(parse("∀x(Fx ∧ ∃y∀zL(yz))")), 3)
        self.assertEqual(len(expansion_steps(parse("∀x(Fx ∧ ∃y∀zL(yz))"), 2)), 3)

    def test_refusals(self):
        with self.assertRaises(ValueError):
            expand(parse("∀xL(xy)"), 2)                # y is free
        with self.assertRaises(ValueError):
            expand(parse("∀xF(a(x))"), 2)             # operation symbol
        with self.assertRaises(ExpansionTooLarge):
            expand(parse("∀x∀y∀z∀w∀v∀u∀t∀s(L(xy) ∧ L(zw) ∧ L(vu) ∧ L(ts))"), 3)
        self.assertIn("symbols", typable(parse("∀x∀y∀z(L(xy) ∨ L(yz) ∨ L(zx))"), 3))
        self.assertIn("atomic parts", typable(parse("∀x∀y(L(xy) ∨ M(yx))"), 3))
        self.assertIsNone(typable(parse("∀x∃yL(xy)"), 3))


class BruteForce(unittest.TestCase):
    def test_expansion_value_equals_the_sentence_value(self):
        rng = random.Random(2451)
        checked = 0
        for _ in range(400):
            f = random_formula(rng, 4)
            for size in (1, 2, 3):
                g = expand(f, size)
                self.assertFalse(any(isinstance(h, Quant) for h in subformulas(g)))
                self.assertFalse(any(isinstance(h, Var) for p in subformulas(g) if isinstance(p, Pred)
                                     for h in p.args))
                for m in self._models(rng, size, 6):
                    model = as_model(m)
                    want = evaluate(f, model)
                    self.assertEqual(want, truth(f, m))             # independent evaluator agrees
                    self.assertEqual(evaluate(g, with_numerals(model)), want, (show(f), size, m))
                    checked += 1
        self.assertGreater(checked, 5000)

    def test_every_model_of_size_two_for_board_sentences(self):
        for s in ["∀x(Fx∧∃y(∼By↔Gx))", "∃xFx→∼∀y(Fy↔Gy)", "∃x(Fx∧∀y∼M(xy))", "∀x∃yM(yx)"]:
            f = parse(s)
            g = expand(f, 2)
            from phl245.logic.models import signature
            sig = signature(f)
            for m in every_model(2, list(sig.atoms), list(sig.preds), list(sig.names)):
                model = as_model(m)
                self.assertEqual(evaluate(g, with_numerals(model)), evaluate(f, model), s)

    @staticmethod
    def _models(rng, size, count):
        from tests.test_models import ATOMS, NAMES, PREDS
        import itertools
        for _ in range(count):
            preds = {p: {t for t in itertools.product(range(size), repeat=k) if rng.random() < 0.5}
                     for p, k in PREDS}
            yield {"size": size, "preds": preds, "atoms": {a: rng.random() < 0.5 for a in ATOMS},
                   "names": {n: rng.randrange(size) for n in NAMES}, "ops": {}}


class Grading(unittest.TestCase):
    F = parse("∀x(Fx → ∃yL(xy))")

    def grade(self, text, f=None, n=2):
        return grade_expansion(f or self.F, n, text)

    def test_the_expansion_is_correct(self):
        text = expansion_text(self.F, 2)
        self.assertEqual(text, "(F0 → L(00) ∨ L(01)) ∧ (F1 → L(10) ∨ L(11))")
        self.assertEqual(self.grade(text), ("correct", "Correct: this is the expansion."))
        self.assertEqual(self.grade("(F0→(L(00)∨L(01)))∧(F1→(L(10)∨L(11)))").verdict, "correct")

    def test_equivalent_forms_are_accepted(self):
        for text in ["(F1 → L(10) ∨ L(11)) ∧ (F0 → L(00) ∨ L(01))",
                     "(∼F0 ∨ L(00) ∨ L(01)) ∧ (∼F1 ∨ L(10) ∨ L(11))",
                     "∼((F0 ∧ ∼L(00) ∧ ∼L(01)) ∨ (F1 ∧ ∼L(10) ∧ ∼L(11)))"]:
            g = self.grade(text)
            self.assertEqual(g.verdict, "correct", (text, g))
            self.assertIn("equivalent", g.message)
        self.assertIn("main connective", self.grade(
            "∼((F0 ∧ ∼L(00) ∧ ∼L(01)) ∨ (F1 ∧ ∼L(10) ∧ ∼L(11)))").message)

    def test_non_equivalent_is_rejected_with_a_row(self):
        for text in ["(F0 → L(00) ∧ L(01)) ∧ (F1 → L(10) ∧ L(11))",          # ∃ expanded as ∧
                     "(F0 → L(00) ∨ L(01)) ∨ (F1 → L(10) ∨ L(11))",          # ∀ expanded as ∨
                     "(F0 → L(00) ∨ L(10)) ∧ (F1 → L(01) ∨ L(11))",          # pairs the wrong way round
                     "F0 → L(00) ∨ L(01)"]:                                  # one member left out
            g = self.grade(text)
            self.assertEqual(g.verdict, "wrong", text)
            self.assertIn("Not equivalent", g.message)
            self.assertRegex(g.message, r"When .*: [TF]")

    def test_a_quantifier_or_variable_left_in_is_rejected(self):
        g = self.grade("(F0 → ∃yL(0y)) ∧ (F1 → ∃yL(1y))")     # the right one-step line: still rejected
        self.assertEqual(g.verdict, "error")
        self.assertIn("still has a quantifier", g.message)
        g = self.grade("(F0 → L(0y)) ∧ (F1 → L(1y))")
        self.assertEqual(g.verdict, "error")
        self.assertIn("y is a variable", g.message)

    def test_letters_and_members_outside_the_sentence(self):
        self.assertIn("2 is not a member of the UD {0, 1}", self.grade("(F0 → L(02)) ∧ F1").message)
        self.assertIn("H is not in the sentence", self.grade("H0").message)
        self.assertIn("takes 1 term", self.grade("L0").message)
        self.assertIn("name letter a", self.grade("Fa").message)
        self.assertIn("Q is not in the sentence", self.grade("Q").message)
        self.assertEqual(self.grade("").verdict, "error")
        self.assertIn("Not well formed", self.grade("(F0 →").message)

    def test_identity_between_numerals_is_fixed(self):
        f = parse("∃x∃y(Fx ∧ Fy ∧ x≠y)")
        self.assertEqual(grade_expansion(f, 2, "(F0 ∧ F1) ∨ (F1 ∧ F0)").verdict, "correct")
        self.assertEqual(grade_expansion(f, 2, "F0 ∨ F1").verdict, "wrong")
        self.assertEqual(compare(parse("0=0", numerals=True), parse("F0 ∨ ∼F0", numerals=True))[0],
                         "equivalent")

    def test_too_many_atomic_parts(self):
        f = parse("∀x(Fx ∨ Gx ∨ Hx ∨ Ix ∨ Jx)")
        g = grade_expansion(f, 3, expansion_text(f, 3))
        self.assertEqual(g.verdict, "too_big")
        self.assertIn(f"only up to {MAX_ATOMS}", g.message)

    def test_grading_is_quick_at_the_cap(self):
        f = parse("∀x∃y(L(xy) ∨ Fy)")               # 12 atomic parts at three members
        text = expansion_text(f, 3)
        self.assertIsNone(typable(f, 3))
        start = time.perf_counter()
        self.assertEqual(grade_expansion(f, 3, text).verdict, "correct")
        self.assertEqual(grade_expansion(f, 3, text.replace("∨", "∧", 1)).verdict, "wrong")
        self.assertLess(time.perf_counter() - start, 2.0)

    def test_board_steps_are_refused_and_finals_accepted(self):
        with open(FIXTURE, encoding="utf-8") as fh:
            boards = json.load(fh)["expansions"]
        for b in boards:
            f = parse(b["sentence"])
            self.assertEqual(grade_expansion(f, b["ud"], b["final"]).verdict, "correct", b["id"])
            for step in b["steps"]:
                g = grade_expansion(f, b["ud"], step)
                self.assertEqual(g.verdict, "error", b["id"])
                self.assertIn("quantifier", g.message)

    def test_symbol_limit_applies(self):
        self.assertGreater(MAX_SYMBOLS, 50)
        g = grade_expansion(self.F, 2, " ∧ ".join(["F0"] * 150))
        self.assertEqual(g.verdict, "error")


if __name__ == "__main__":
    unittest.main()
