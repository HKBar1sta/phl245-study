"""Truth-table tests. Expected values are fixed by the connective tables the lecturer states
(L [OhKZScBoCVM 01:43-08:17]) and by textbook theorems (B ch2 §8), not by the engine."""
import unittest

from phl245.logic import semantics as sem
from phl245.logic.syntax import parse

T, F = True, False


class Connectives(unittest.TestCase):
    def test_tables(self):
        # rows in splitting order: TT, TF, FT, FF  (L [OhKZScBoCVM 11:35])
        self.assertEqual(sem.column(parse("∼P"), ["P"]), [F, T])
        self.assertEqual(sem.column(parse("P ∧ Q"), ["P", "Q"]), [T, F, F, F])
        self.assertEqual(sem.column(parse("P ∨ Q"), ["P", "Q"]), [T, T, T, F])
        self.assertEqual(sem.column(parse("P → Q"), ["P", "Q"]), [T, F, T, T])
        self.assertEqual(sem.column(parse("P ↔ Q"), ["P", "Q"]), [T, F, F, T])

    def test_row_order_three_letters(self):
        rows = sem.assignments(["P", "Q", "R"])
        self.assertEqual([r["P"] for r in rows], [T, T, T, T, F, F, F, F])
        self.assertEqual([r["Q"] for r in rows], [T, T, F, F, T, T, F, F])
        self.assertEqual([r["R"] for r in rows], [T, F, T, F, T, F, T, F])


class Properties(unittest.TestCase):
    def test_sentences(self):
        self.assertEqual(sem.classify_sentence(parse("P ∨ ∼P")), "tautology")       # L [X4sflV8wQeo 10:53]
        self.assertEqual(sem.classify_sentence(parse("P ∧ ∼P")), "contradiction")   # L [X4sflV8wQeo 10:53]
        self.assertEqual(sem.classify_sentence(parse("P")), "contingent")

    def test_textbook_theorems_are_tautologies(self):
        # B ch2 §8: RT40, T63-T66, T90, T54
        for t in ["∼(P→Q) ↔ P∧∼Q", "P ∧ Q ↔ ∼(∼P∨∼Q)", "P ∨ Q ↔ ∼(∼P∧∼Q)", "∼(P∧Q) ↔ ∼P ∨ ∼Q",
                  "∼(P∨Q) ↔ ∼P ∧ ∼Q", "∼(P↔Q) ↔ (P↔∼Q)", "P ∨ (Q∨R) ↔ (P∨Q) ∨ R"]:
            self.assertEqual(sem.classify_sentence(parse(t)), "tautology", t)

    def test_unless_forms_equivalent(self):
        # L [ULnySRIpL3Q 10:30]: "P unless Q" is ∼P → Q, ∼Q → P, P ∨ Q
        self.assertTrue(sem.are_equivalent([parse("∼P → Q"), parse("∼Q → P"), parse("P ∨ Q")]))

    def test_validity(self):
        # B ch2 §8 examples (valid arguments) and one invalid form (B ch2 §4, "not an instance of mtp")
        self.assertTrue(sem.is_valid([parse("R→Q"), parse("R∨S"), parse("S→R")], parse("P→Q")))
        self.assertTrue(sem.is_valid([parse("P→U"), parse("P∨Q"), parse("Q→V")], parse("U∨V")))
        self.assertFalse(sem.is_valid([parse("W∨T"), parse("T")], parse("∼W")))
        self.assertEqual(sem.counterexample_rows([parse("W∨T"), parse("T")], parse("∼W")), [1])

    def test_consistency(self):
        self.assertTrue(sem.is_consistent([parse("P → Q"), parse("∼Q")]))
        self.assertFalse(sem.is_consistent([parse("P → Q"), parse("P"), parse("∼Q")]))
        self.assertEqual(sem.consistent_rows([parse("P → Q"), parse("∼Q")]), [4])


class FullTable(unittest.TestCase):
    def test_one_column_per_connective_occurrence(self):
        # finding 6: (P ∧ Q) ↔ (P ∧ Q) has three connectives, so three columns, innermost first
        f = parse("(P ∧ Q) ↔ (P ∧ Q)")
        steps = sem.table([f])["steps"][0]
        self.assertEqual([g for g, _ in steps], [parse("P ∧ Q"), parse("P ∧ Q"), f])
        self.assertEqual(steps[0][1], [T, F, F, F])
        self.assertEqual(steps[1][1], [T, F, F, F])
        self.assertEqual(steps[2][1], [T, T, T, T])
        self.assertEqual(sem.table([f])["columns"][0], steps[2][1])

    def test_sentence_letters_only(self):
        t = sem.table([parse("P")])
        self.assertEqual(t["steps"], [[]])
        self.assertEqual(t["columns"], [[T, F]])

    def test_long_negation_runs_evaluate(self):
        f = parse("∼" * 199 + "R")
        self.assertEqual(sem.column(f, ["R"]), [F, T])


if __name__ == "__main__":
    unittest.main()
