"""Grading predicate symbolizations (practice.judge_predicate_symbolization) and the parser message for
a predicate with several unbracketed terms."""
import time
import unittest
from unittest import mock

from phl245.logic.models import Decision

from phl245.logic.practice import (is_predicate_drill, judge_drill, judge_predicate_symbolization,
                                   judge_symbolization, parse_scheme, scheme_rows)
from phl245.logic.syntax import ParseError, parse

DRILL = {"id": "t-p1", "english": "Every frog is green, and somebody loves Alice.",
         "scheme": {"F1": "{1} is a frog", "G1": "{1} is green", "L2": "{1} loves {2}", "a": "Alice"},
         "answer": "∀x(Fx → Gx) ∧ ∃yL(ya)",
         "alternatives": ["∼∃x(Fx ∧ ∼Gx) ∧ ∃yL(ya)"]}


def judge(text, drill=DRILL):
    return judge_predicate_symbolization(text, drill)


class Verdicts(unittest.TestCase):
    def test_correct_identical_and_alpha_equivalent(self):
        self.assertEqual(judge("∀x(Fx → Gx) ∧ ∃yL(ya)"), ("correct", "Correct."))
        self.assertEqual(judge("(∀x(Fx → Gx) ∧ ∃yL(ya))")[0], "correct")      # official notation
        verdict, message = judge("∀z(Fz → Gz) ∧ ∃xL(xa)")
        self.assertEqual(verdict, "correct")
        self.assertIn("other variable letters", message)

    def test_correct_alternative(self):
        verdict, message = judge("∼∃y(Fy ∧ ∼Gy) ∧ ∃zL(za)")
        self.assertEqual(verdict, "correct")
        self.assertIn("accepted", message)

    def test_wrong_shows_a_model(self):
        verdict, message = judge("∀x(Fx ∧ Gx) ∧ ∃yL(ya)")
        self.assertEqual(verdict, "wrong")
        self.assertIn("Not equivalent", message)
        self.assertIn("UD: {", message)
        self.assertIn("your sentence is false", message)
        verdict, message = judge("∀x(Fx → Gx) ∧ ∃yL(ay)")            # who loves whom, reversed
        self.assertEqual(verdict, "wrong")
        self.assertIn("L: {", message)
        self.assertIn("a: ", message)

    def test_wrong_quantifier_order(self):
        drill = {"id": "t", "scheme": {"L2": "{1} loves {2}"}, "answer": "∀x∃yL(xy)"}
        verdict, message = judge("∃y∀xL(xy)", drill)
        self.assertEqual(verdict, "wrong")
        self.assertIn("your sentence is false", message)

    def test_unverified_is_never_correct_and_says_so(self):
        verdict, message = judge("∀x(∼Gx → ∼Fx) ∧ ∃yL(ya)")      # equivalent, but not listed
        self.assertEqual(verdict, "unverified")
        self.assertNotIn("Correct", message)
        self.assertIn("NOT a proof", message)
        self.assertIn("∀x(Fx → Gx) ∧ ∃yL(ya)", message)            # the key, to compare with
        self.assertIn("1 member", message)
        self.assertIn("3 members", message)
        self.assertIn("every model with 1 to 3 members was checked", message)

    def test_unverified_after_a_sampled_search_says_which_sizes_were_complete(self):
        drill = {"id": "t", "scheme": {"F1": "{1} is a frog", "G1": "{1} is green", "H1": "{1} is happy",
                                       "L2": "{1} loves {2}", "M2": "{1} meets {2}", "a": "Alice",
                                       "b": "Bob"},
                 "answer": "∀x(Fx ∧ Gx → ∃y(L(xy) ∧ M(ya))) ∧ Hb"}
        verdict, message = judge("∀x(Fx → (Gx → ∃y(L(xy) ∧ M(ya)))) ∧ Hb", drill)
        self.assertEqual(verdict, "unverified")
        self.assertIn("picked at random", message)
        self.assertIn("every model with 1 to 2 members was checked, larger ones only in part", message)

    def test_errors(self):
        cases = {
            "∀x(Fx → ": "Not a well-formed sentence",
            "∀x(Fx → Hx) ∧ ∃yL(ya)": "H is not in the abbreviation scheme",
            "∀x(Fx → Gx) ∧ ∃yL(yb)": "b is not in the abbreviation scheme",
            "∀x(Fx → Gx) ∧ P": "P is not in the abbreviation scheme",
            "∀xF(xa)": "In the scheme F takes one term ({1} is a frog), but your sentence gives it two terms",
            "∀x(Fx → Gx) ∧ ∃yLy": "In the scheme L takes two terms",
            "∀x(Fx → Gy)": "y is free",
            "∀x(Fx → Gy) ∧ L(za)": "y and z are free",
            "∀xFa(x)": "a is a name in the scheme (Alice)",
            "F(aa) ∧ Fa": "F is used with two terms and with one term",
            "Fx": "x is free",
        }
        for text, words in cases.items():
            verdict, message = judge(text)
            self.assertEqual(verdict, "error", text)
            self.assertIn(words, message, text)

    def test_unbracketed_terms_message(self):
        verdict, message = judge("∀x(Fdx → Gx)")
        self.assertEqual(verdict, "error")
        self.assertIn("F is used here with two terms", message)
        self.assertIn("must be written with its terms in brackets: F(dx)", message)
        with self.assertRaises(ParseError) as cm:
            parse("∀x(∃y(Fdx→A(y)))")                 # the lecturer's not-well-formed example
        self.assertIn("F(dx)", cm.exception.message)
        with self.assertRaises(ParseError) as cm:
            parse("Gabc")
        self.assertIn("G is used here with three terms", cm.exception.message)
        self.assertIn("G(abc)", cm.exception.message)
        with self.assertRaises(ParseError) as cm:
            parse("Faf(b)")
        self.assertIn("F(af(b))", cm.exception.message)
        self.assertEqual(parse("F(dx)"), parse("F(d,x)"))       # the bracketed form is fine

    def test_bad_stored_answer_is_a_controlled_error(self):
        for change in [{"answer": "∀x(Fx →"}, {"answer": "Fx"}, {"answer": "∀xHx"},
                       {"alternatives": ["∀xF(xx)"]}, {"scheme": {"F1": "frogs", "G1": "{1} is green"}},
                       {"scheme": {"F": "{1} is a frog"}}]:
            drill = {**DRILL, **change}
            verdict, message = judge("∀x(Fx → Gx) ∧ ∃yL(ya)", drill)
            self.assertEqual(verdict, "error", change)
            self.assertIn("stored", message, change)

    def test_typical_drill_is_fast(self):
        # four predicate letters (two of them two-place) and two names; an equivalent answer that is
        # not listed makes the search run to its end
        drill = {"id": "t", "scheme": {"F1": "{1} is a frog", "G1": "{1} is green", "L2": "{1} loves {2}",
                                       "M2": "{1} meets {2}", "a": "Alice", "b": "Bob"},
                 "answer": "∀x(Fx ∧ Gx → ∃y(L(xy) ∧ M(yb))) ∧ L(ab)"}
        for text in ["∀x(Fx → (Gx → ∃y(L(xy) ∧ M(yb)))) ∧ L(ab)",      # unverified
                     "∀x(Fx ∧ Gx → ∃y(L(yx) ∧ M(yb))) ∧ L(ab)",        # wrong
                     "∀z(Fz ∧ Gz → ∃w(L(zw) ∧ M(wb))) ∧ L(ab)"]:       # correct
            start = time.perf_counter()
            judge(text, drill)
            self.assertLess(time.perf_counter() - start, 2.0, text)   # generous: about 0.1 s here


MONADIC = {"id": "t-m1", "english": "Every frog is green.",
           "scheme": {"F1": "{1} is a frog", "G1": "{1} is green", "a": "Alice"},
           "answer": "∀x(Fx → Gx)"}


class MonadicExact(unittest.TestCase):
    """Drills whose answer is monadic: equivalence is decided exactly (models.decide_monadic)."""

    def test_unlisted_equivalent_is_correct(self):
        for text in ["∼∃x(Fx ∧ ∼Gx)", "∀x(∼Gx → ∼Fx)", "∀x(∼Fx ∨ Gx)", "∀y∀x(Fx → Gx)",
                     "∀x(Fx → Gx) ∧ (Fa → Ga)"]:
            verdict, message = judge(text, MONADIC)
            self.assertEqual(verdict, "correct", text)
            self.assertIn("logically equivalent to ∀x(Fx → Gx)", message)
            self.assertIn("decided this exactly", message)

    def test_confinement_with_a_sentence_letter(self):
        drill = {"id": "t", "scheme": {"F1": "{1} is a frog", "P": "it rains"}, "answer": "∃xFx → P"}
        self.assertEqual(judge("∀x(Fx → P)", drill)[0], "correct")
        verdict, message = judge("∃x(Fx → P)", drill)
        self.assertEqual(verdict, "wrong")
        self.assertIn("UD: {", message)

    def test_wrong_gets_a_model_even_when_it_needs_many_members(self):
        verdict, message = judge("∃x(Fx ∧ Gx)", MONADIC)
        self.assertEqual(verdict, "wrong")
        self.assertIn("UD: {0}", message)
        # the key needs seven of the eight types of F, G, H; the attempt all eight: they differ only in
        # a model with exactly seven members (the old search went to 3)
        parts = ["∃x(" + " ∧ ".join(p + "x" if keep else "∼" + p + "x" for p, keep in zip("FGH", bits)) + ")"
                 for bits in [(a, b, c) for a in (1, 0) for b in (1, 0) for c in (1, 0)]]
        drill = {"id": "t", "scheme": {"F1": "f {1}", "G1": "g {1}", "H1": "h {1}"},
                 "answer": " ∧ ".join(parts[:-1])}
        verdict, message = judge(" ∧ ".join(parts), drill)
        self.assertEqual(verdict, "wrong")
        self.assertIn("UD: {0, 1, 2, 3, 4, 5, 6}\n", message)            # seven members

    def test_many_place_and_identity_drills_unchanged(self):
        # an equivalent answer that is not listed stays 'unverified' outside the monadic fragment
        self.assertEqual(judge("∀x(∼Gx → ∼Fx) ∧ ∃yL(ya)")[0], "unverified")
        identity = {"id": "t", "scheme": {"F1": "{1} is a frog", "a": "Alice"},
                    "answer": "∀x(Fx → x = a)"}
        self.assertEqual(judge("∼∃x(Fx ∧ ∼x = a)", identity)[0], "unverified")
        self.assertEqual(judge("∀x(Fx → a = x)", identity)[0], "unverified")
        # a monadic attempt against a non-monadic answer: as before
        self.assertEqual(judge("∃xFx ∧ ∃yL(ya)")[0], "wrong")

    def test_too_big_falls_back(self):
        drill = {"id": "t", "scheme": {"A1": "a {1}", "B1": "b {1}", "C1": "c {1}", "D1": "d {1}",
                                       "E1": "e {1}"},
                 "answer": "∀x∃y(Ax ∧ By → Cx ∨ Dy ∨ Ex)"}
        verdict, message = judge("∀x∃y(Ax → (By → Cx ∨ Dy ∨ Ex))", drill)
        self.assertEqual(verdict, "unverified")
        self.assertIn("NOT a proof", message)
        with mock.patch("phl245.logic.practice.decide_monadic",
                        return_value=Decision("too_big", {"reason": "test"})):
            self.assertEqual(judge("∼∃x(Fx ∧ ∼Gx)", MONADIC)[0], "unverified")
            self.assertEqual(judge("∃x(Fx ∧ Gx)", MONADIC)[0], "wrong")       # the search still runs
            self.assertEqual(judge("∀y(Fy → Gy)", MONADIC)[0], "correct")     # alpha-equal, as before

    def test_errors_come_first(self):
        for text, words in [("∀x(Fx → Hx)", "H is not in the abbreviation scheme"),
                            ("∀xF(xa)", "In the scheme F takes one term"),
                            ("∀x(Fx → Gy)", "y is free"), ("∀x(Fx →", "Not a well-formed sentence")]:
            verdict, message = judge(text, MONADIC)
            self.assertEqual(verdict, "error", text)
            self.assertIn(words, message, text)

    def test_unit5_style_drills_are_fast(self):
        drill = {"id": "t", "scheme": {k + "1": "{1} " + k for k in "ABCDEFGHJK"},
                 "answer": "∀x(Hx ∧ Bx ∧ ∼Dx → Jx ∨ ∼∃y(Ay ∧ Ky))"}
        cases = [("∀x(Hx ∧ Bx ∧ ∼Dx → Jx) ∨ ∼∃y(Ay ∧ Ky)", "correct"),          # exact
                 ("∃y(Ay ∧ Ky) → ∀x(Bx ∧ Hx → Dx ∨ Jx)", "correct"),            # exact
                 ("∀x(Hx ∧ Bx ∧ ∼Dx → Jx) ∧ ∼∃y(Ay ∧ Ky)", "wrong")]
        for text, expected in cases:
            start = time.perf_counter()
            verdict, _ = judge(text, drill)
            self.assertLess(time.perf_counter() - start, 1.0, text)
            self.assertEqual(verdict, expected, text)


class Dispatch(unittest.TestCase):
    def test_which_judge(self):
        sentential = {"id": "s", "scheme": {"R": "it rains", "T": "it is cold"}, "answer": "T ∨ R"}
        self.assertFalse(is_predicate_drill(sentential))
        self.assertTrue(is_predicate_drill(DRILL))
        self.assertTrue(is_predicate_drill({"scheme": {"P": "p", "a": "Alice"}, "answer": "P"}))
        # a scheme of sentence letters only is a sentential drill whatever its answer says (the
        # validator rejects such a drill if its answer is not sentential)
        self.assertFalse(is_predicate_drill({"scheme": {"P": "p"}, "answer": "∀xFx"}))
        self.assertTrue(is_predicate_drill({"scheme": {"P": "p", "a1": "the cousin of {1}"}, "answer": "P"}))
        # the truth-table judge is untouched and still used for sentential drills
        self.assertEqual(judge_drill("R ∨ T", sentential), judge_symbolization("R ∨ T", sentential))
        self.assertEqual(judge_drill("R ∨ T", sentential)[0], "right")
        self.assertEqual(judge_drill("∀z(Fz → Gz) ∧ ∃xL(xa)", DRILL)[0], "correct")

    def test_scheme_reading_and_rows(self):
        s = parse_scheme(DRILL["scheme"])
        self.assertEqual(s.preds["L"], (2, "{1} loves {2}"))
        self.assertEqual(s.names, {"a": "Alice"})
        self.assertEqual(scheme_rows({"a": "Alice", "P": "it rains", "L2": "{1} loves {2}", "F1": "{1} is a frog"}),
                         [("F", "{1} is a frog"), ("L", "{1} loves {2}"), ("P", "it rains"), ("a", "Alice")])
        for bad in [{"F": "{1} is a frog"}, {"F1": "is a frog"}, {"L2": "{1} loves"},
                    {"F1": "{1} is a frog", "F2": "{1} {2}"}, {"i": "a variable"}, {"F1": " "}, {},
                    {"F0": "x"}, {"Q1": "{1} is"}]:
            with self.assertRaises(ValueError, msg=bad):
                parse_scheme(bad)


if __name__ == "__main__":
    unittest.main()
