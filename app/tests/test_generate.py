import random
import unittest

from phl245.logic import generate as gen
from phl245.logic import semantics as sem
from phl245.logic.syntax import classify, informal, official, parse, tokenize


class Describe(unittest.TestCase):
    def test_connective_named_in_words_with_position(self):
        # finding 15: the trainer's feedback names the connective and where it stands
        text = "(P ∨ Q) → R"
        self.assertEqual(gen.main_connective_index(text), 5)
        said = gen.describe_connective(text, 5)
        self.assertIn("conditional →", said)
        self.assertIn("position 6", said)
        self.assertIn("conjunction ∧", gen.describe_connective("P ∧ Q", 1))
        self.assertIn("negation ∼", gen.describe_connective("∼P", 0))
        self.assertIn("position 2", gen.describe_connective("[∼P ∧ Q]", 1))

    def test_every_generated_question_can_be_described(self):
        rng = random.Random(7)
        for _ in range(100):
            q = gen.syntax_question(rng)
            if q["main"] is not None:
                self.assertIn(f"position {q['main'] + 1}", gen.describe_connective(q["text"], q["main"]))


class MainConnective(unittest.TestCase):
    def test_index(self):
        cases = {"P ∧ Q ∧ R": 3, "P ∨ Q → R": 3, "(P ∨ Q)": 2, "∼(P ∧ Q)": 0, "∼P ∧ Q": 2,
                 "((S ∧ T) → (R ∧ Z))": 6, "P ∨ (Q → P ∧ R)": 1, "∼∼P": 0, "P": None,
                 "(P → Q) → R": 5, "∼(P ∧ Q) ↔ R ∨ (S ∧ T)": 6}
        for text, want in cases.items():
            self.assertEqual(gen.main_connective_index(text), want, text)

    def test_agrees_with_parser(self):
        rng = random.Random(7)
        for _ in range(400):
            f = gen.random_formula(rng, "PQRS", 3)
            for text in (official(f), informal(f)):
                i = gen.main_connective_index(text)
                toks = [v for _k, v, _p in tokenize(text)]
                from phl245.logic.syntax import main_connective
                self.assertEqual(toks[i] if i is not None else None, main_connective(f), text)


class Generated(unittest.TestCase):
    def test_syntax_questions_are_what_they_claim(self):
        rng = random.Random(1)
        seen = set()
        for _ in range(600):
            q = gen.syntax_question(rng)
            self.assertEqual(classify(q["text"])[0], q["kind"], q["text"])
            seen.add(q["kind"])
            if q["kind"] == "not well formed":
                self.assertTrue(q["reason"])
        self.assertEqual(seen, {"official", "informal", "not well formed"})

    def test_truth_table_problems(self):
        rng = random.Random(2)
        for want in ("tautology", "contradiction", "contingent"):
            for _ in range(15):
                self.assertEqual(sem.classify_sentence(gen.sentence_problem(rng, want)), want)
        for want in (True, False):
            for _ in range(15):
                self.assertEqual(sem.is_consistent(gen.set_problem(rng, want)), want)
                premises, conclusion = gen.argument_problem(rng, want)
                self.assertEqual(sem.is_valid(premises, conclusion), want)
                self.assertTrue(sem.is_consistent(premises))
                from phl245.logic.syntax import Atom
                self.assertLessEqual(sum(isinstance(f, Atom) for f in premises + [conclusion]), 1)


if __name__ == "__main__":
    unittest.main()
