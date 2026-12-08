"""The content validator must catch formulas the app could not parse or grade (findings 3 and 7)."""
import json
import os
import tempfile
import unittest

from tools import validate_content as vc


def unit_file(folder, quiz=(), drills=()):
    path = os.path.join(folder, "unit9.json")
    with open(path, "w", encoding="utf-8") as fh:
        json.dump({"unit": 9, "title": "t", "sections": [], "cards": [], "quiz": list(quiz),
                   "drills": list(drills)}, fh)
    return path


def question(prompt, options, answer=0):
    return {"id": "u9-q1", "type": "mc", "prompt": prompt, "options": options, "answer": answer,
            "explain": "e", "source": "app", "certainty": "clear", "cite": []}


def drill(answer, scheme=None):
    return {"id": "u9-d1", "english": "e", "scheme": scheme or {"P": "p"}, "answer": answer,
            "explain": "e", "source": "app", "certainty": "clear", "cite": []}


class Validator(unittest.TestCase):
    def problems(self, **kw):
        vc.errors.clear()
        self.addCleanup(vc.errors.clear)
        with tempfile.TemporaryDirectory() as folder:
            vc.check_unit(unit_file(folder, **kw), set(), None)
        return list(vc.errors)

    def test_looks_like_formula(self):
        for text in ["P → Q", "(P ∧ Q)", "[P ∨ Q]", "∼P", "H → W", "P∧Q"]:
            self.assertTrue(vc.looks_like_formula(text), text)
        for text in ["∧", "∨ (or)", "True", "P", "Both ∨ equally", "It is a tautology", "P and Q"]:
            self.assertFalse(vc.looks_like_formula(text), text)

    def test_quiz_option_that_looks_like_a_formula_must_parse(self):
        errors = self.problems(quiz=[question("Symbolize it.", ["Q → P", "H → W"])])
        self.assertEqual(len(errors), 1)
        self.assertIn("'H → W' does not parse", errors[0])
        self.assertEqual(self.problems(quiz=[question("Symbolize it.", ["Q → P", "P → Q"])]), [])

    def test_lone_capital_letter_beside_formulas_must_be_a_sentence_letter(self):
        # round 2, finding 3: the keyed option "H" slipped through, and "H" cannot be parsed alone
        errors = self.problems(quiz=[question("Symbolize it.", ["P → Q", "H", "Q → P"], answer=1)])
        self.assertEqual(len(errors), 1)
        self.assertIn("'H'", errors[0])
        self.assertIn("sentence letter", errors[0])
        for letter in "AOJ":
            self.assertEqual(len(self.problems(quiz=[question("Symbolize it.", ["P ∧ Q", letter])])), 1)
        errors = self.problems(quiz=[question("Symbolize it.", ["H ", "P → Q"])])      # spaces ignored
        self.assertEqual(len(errors), 1)
        for letter in "PQRSTUVWXYZ":
            self.assertEqual(self.problems(quiz=[question("Symbolize it.", ["P → Q", letter])]), [])
        # no formula-like option: the letters are not formulas here
        self.assertEqual(self.problems(quiz=[question("Which letter?", ["H", "W"])]), [])
        self.assertEqual(self.problems(quiz=[question("Which letter?", ["H", "True"])]), [])
        # notation questions keep their exemption
        self.assertEqual(self.problems(quiz=[question("Which is NOT well-formed?", ["P ∧ Q", "H"])]), [])
        self.assertEqual(self.problems(quiz=[question("Which is in informal notation?",
                                                      ["H", "P ∧ Q"])]), [])

    def test_prose_options_and_syntax_questions_are_not_checked(self):
        self.assertEqual(self.problems(quiz=[question("Symbolize it.", ["Q → P", "It is true"])]), [])
        self.assertEqual(self.problems(quiz=[question("Which is NOT well-formed?",
                                                      ["P ∧ Q ∨ P", "P ∧ Q"])]), [])

    def test_drill_answer_must_be_sentential(self):
        errors = self.problems(drills=[drill("P ∧ Fa")])
        self.assertTrue(any("sentential" in e for e in errors), errors)
        errors = self.problems(drills=[drill("P ∧ ∀xFx")])
        self.assertTrue(any("sentential" in e for e in errors), errors)
        self.assertEqual(self.problems(drills=[drill("P ∧ ∼P")]), [])

    def test_drill_answer_must_parse(self):
        errors = self.problems(drills=[drill("[P ∧ P)")])
        self.assertTrue(any("does not parse" in e for e in errors), errors)

    def test_u3_q12_uses_sentence_letters(self):
        from phl245.logic.semantics import classify_sentence
        from phl245.logic.syntax import parse
        with open(os.path.join(vc.CONTENT, "unit3.json"), encoding="utf-8") as fh:
            q = next(q for q in json.load(fh)["quiz"] if q["id"] == "u3-q12")
        self.assertIn("P = one is happy", q["prompt"])
        self.assertIn("Q = one is healthy", q["prompt"])
        self.assertEqual(q["options"][q["answer"]], "P → Q")
        for option in q["options"]:
            self.assertEqual(classify_sentence(parse(option)), "contingent")
        for text in (q["prompt"], q["explain"], *q["options"]):
            self.assertNotRegex(text, r"\b[HW]\b")

    def test_the_shipped_content_is_clean(self):
        """The whole shipped content, as `tools/validate_content.py` checks it, including the model
        search of every alternative of a non-monadic drill. The searches come from the validator's cache
        (app/.validate_cache.json) when it has them, so this is quick once the validator has run; on a
        cold cache it runs them all (about a minute) and fills the cache. How the cache itself behaves
        is tested in tests/test_validate_cache.py."""
        vc.errors.clear()
        self.addCleanup(vc.errors.clear)
        import io
        from contextlib import redirect_stdout
        with redirect_stdout(io.StringIO()):
            self.assertEqual(vc.main(), 0, vc.errors)


if __name__ == "__main__":
    unittest.main()
