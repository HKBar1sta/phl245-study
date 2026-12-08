"""The content validator on predicate drills (Unit 5 on)."""
import contextlib
import json
import os
import tempfile
import unittest
from unittest import mock

from tests.test_validate_content import unit_file
from tools import validate_content as vc

SCHEME = {"F1": "{1} is a frog", "G1": "{1} is green", "L2": "{1} loves {2}", "a": "Alice"}


def pdrill(answer="∀x(Fx → Gx) ∧ ∃yL(ya)", scheme=None, **extra):
    return {"id": "u9-d1", "english": "e", "scheme": scheme or SCHEME, "answer": answer, "explain": "e",
            "source": "app", "certainty": "clear", "cite": [], **extra}


@contextlib.contextmanager
def reviewed(*drills):
    """The validator's list of reviewed alternatives (tools/reviewed_alternatives.json) replaced by one
    holding exactly the current alternatives of these drills, as `--mark-reviewed` would add them: an
    alternative on a drill that is not monadic passes only once a reviewer has proved it and marked it."""
    entries = dict(pair for d in drills for pair in vc.drill_alternatives_to_review(d))
    with tempfile.TemporaryDirectory() as folder:
        path = os.path.join(folder, "reviewed.json")
        with open(path, "w", encoding="utf-8") as fh:
            json.dump({"format": 1, "reviewed": entries}, fh)
        with mock.patch.object(vc, "REVIEWED_PATH", path):
            yield


class PredicateDrills(unittest.TestCase):
    def problems(self, *drills):
        vc.errors.clear()
        self.addCleanup(vc.errors.clear)
        with tempfile.TemporaryDirectory() as folder:
            vc.check_unit(unit_file(folder, drills=drills), set(), None)
        return list(vc.errors)

    def assertProblem(self, words, *drills):
        errors = self.problems(*drills)
        self.assertTrue(any(words in e for e in errors), errors)

    def test_good_drill(self):
        self.assertEqual(self.problems(pdrill()), [])
        good = pdrill(alternatives=["∼∃x(Fx ∧ ∼Gx) ∧ ∃yL(ya)", "∀x(∼Gx → ∼Fx) ∧ ∼∀y∼L(ya)"])
        with reviewed(good):
            self.assertEqual(self.problems(good), [])
        with reviewed():                         # not marked as reviewed: both are reported
            self.assertEqual(sum("has not been reviewed" in e for e in self.problems(good)), 2)

    def test_bad_alternative(self):
        self.assertProblem("is not equivalent to the answer",
                           pdrill(alternatives=["∀x(Fx ∧ Gx) ∧ ∃yL(ya)"]))
        self.assertProblem("UD: {", pdrill(alternatives=["∀x(Fx → Gx) ∧ ∃yL(ay)"]))
        self.assertProblem("is the answer again", pdrill(alternatives=["∀z(Fz → Gz) ∧ ∃wL(wa)"]))
        self.assertProblem("does not parse", pdrill(alternatives=["∀x(Fx → Gx"]))
        self.assertProblem("must be a list", pdrill(alternatives="∀x(Fx → Gx)"))

    def test_monadic_alternatives_are_decided_exactly(self):
        scheme = {"F1": "{1} is a frog", "G1": "{1} is green", "P": "it rains"}
        good = pdrill("∀x(Fx → Gx) ∧ P", scheme,
                      alternatives=["∼∃x(Fx ∧ ∼Gx) ∧ P", "∀x(P ∧ (Fx → Gx))"])
        self.assertEqual(self.problems(good), [])
        # not equivalent: differs only in a model where nothing is a frog
        self.assertProblem("is not equivalent to the answer",
                           pdrill("∀x(Fx → Gx) ∧ P", scheme, alternatives=["∃x(Fx ∧ Gx) ∧ P"]))
        # differs only in a model with seven members, beyond the old search
        parts = ["∃x(" + " ∧ ".join(p + "x" if keep else "∼" + p + "x" for p, keep in zip("FGH", bits)) + ")"
                 for bits in [(a, b, c) for a in (1, 0) for b in (1, 0) for c in (1, 0)]]
        big = {"F1": "f {1}", "G1": "g {1}", "H1": "h {1}"}
        self.assertProblem("UD: {0, 1, 2, 3, 4, 5, 6};",
                           pdrill(" ∧ ".join(parts[:-1]), big, alternatives=[" ∧ ".join(parts)]))
        # an alternative that cannot be decided is an error, not a pass
        five = {k + "1": "{1} " + k for k in "ABCDE"}
        self.assertProblem("could not be decided exactly",
                           pdrill("∀x∃y(Ax ∧ By → Cx ∨ Dy ∨ Ex)", five,
                                  alternatives=["∀x∃y(Ax → (By → Cx ∨ Dy ∨ Ex))"]))

    def test_wrong_arity(self):
        self.assertProblem("In the scheme F takes one term", pdrill("∀xF(xa) ∧ ∀yGy ∧ ∃yL(ya)"))
        self.assertProblem("In the scheme L takes two terms",
                           pdrill(alternatives=["∀x(Fx → Gx) ∧ ∃yLy"]))

    def test_free_variable(self):
        self.assertProblem("is not a sentence: y free", pdrill("∀x(Fx → Gy) ∧ ∃yL(ya)"))

    def test_unknown_and_unused_letters(self):
        self.assertProblem("H is not in the abbreviation scheme", pdrill("∀x(Fx → Hx) ∧ ∃yL(ya)"))
        self.assertProblem("b is not in the abbreviation scheme", pdrill("∀x(Fx → Gx) ∧ ∃yL(yb)"))
        self.assertProblem("does not use the scheme letters ['a']", pdrill("∀x(Fx → Gx) ∧ ∃y∃zL(yz)"))

    def test_bad_scheme(self):
        self.assertProblem("bad scheme", pdrill(scheme={**SCHEME, "L2": "{1} loves"}))
        self.assertProblem("bad scheme", pdrill(scheme={**SCHEME, "F": "{1} is a frog"}))
        self.assertProblem("bad scheme", pdrill(scheme={**SCHEME, "F2": "{1} {2}"}))

    def test_sentential_drills_as_before(self):
        sentential = pdrill("P → Q", scheme={"P": "p", "Q": "q"})
        self.assertEqual(self.problems(sentential), [])
        self.assertProblem("only for predicate drills", {**sentential, "alternatives": ["∼P ∨ Q"]})
        self.assertProblem("sentential", pdrill("P ∧ Fa", scheme={"P": "p"}))


if __name__ == "__main__":
    unittest.main()
