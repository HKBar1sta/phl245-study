"""Tests for the GTK-free parts of the practice pages: grading a symbolization and reading a
problem typed into the truth-table tool."""
import unittest

from phl245.logic import semantics as sem
from phl245.logic.practice import (EQUIVALENCE_NOTE, MAX_CELLS, MAX_SENTENCES, ProblemTooLarge,
                                   check_problem_size, column_headings, judge_symbolization, ordinal,
                                   parse_problem)
from phl245.logic.syntax import Atom, ParseError, parse

DRILL = {"id": "t-d1", "scheme": {"R": "it rains", "T": "it is cold"}, "answer": "T ∨ R"}


class Judge(unittest.TestCase):
    def test_identical_answer(self):
        self.assertEqual(judge_symbolization("T ∨ R", DRILL), ("right", "Correct."))

    def test_equivalent_but_different_answer_carries_the_note(self):
        # finding 4: padded answers are equivalent, and the feedback says what the app can check
        verdict, message = judge_symbolization("T ∨ R ∨ R ∨ R", DRILL)
        self.assertEqual(verdict, "right")
        self.assertIn("logically equivalent", message)
        self.assertIn("only checks logical equivalence", message)
        self.assertIn("follow the English closely", message)
        self.assertIn("padded", message)
        self.assertTrue(message.endswith(EQUIVALENCE_NOTE))
        self.assertEqual(judge_symbolization("R ∨ T", DRILL)[0], "right")

    def test_wrong_answer_has_no_note(self):
        verdict, message = judge_symbolization("T ∧ R", DRILL)
        self.assertEqual(verdict, "wrong")
        self.assertNotIn("only checks", message)

    def test_mismatched_brackets_are_an_error(self):
        # finding 1 end to end
        drill = {"id": "t", "scheme": {"R": "a", "T": "b"}, "answer": "∼R → T"}
        self.assertEqual(judge_symbolization("[∼R → T)", drill)[0], "error")
        self.assertEqual(judge_symbolization("[∼R → T]", drill)[0], "right")

    def test_errors(self):
        self.assertEqual(judge_symbolization("T ∨", DRILL)[0], "error")
        self.assertEqual(judge_symbolization("Fa", DRILL)[0], "error")
        self.assertEqual(judge_symbolization("S ∨ R", DRILL)[0], "error")      # S not in the scheme
        self.assertEqual(judge_symbolization("∼" * 500 + "R", DRILL)[0], "error")
        self.assertEqual(judge_symbolization("∼" * 199 + "R", DRILL)[0], "wrong")

    def test_bad_key_is_a_controlled_error(self):
        # finding 7: a key that is not sentential, not over the scheme, or not a sentence at all
        for key in ["R ∧ Fa", "R ∧ S", "R ∧", "∀xFx"]:
            drill = {"id": "t", "scheme": {"R": "a"}, "answer": key}
            verdict, message = judge_symbolization("R", drill)
            self.assertEqual(verdict, "error", key)
            self.assertIn("stored", message)


class Problem(unittest.TestCase):
    def test_kinds(self):
        self.assertEqual(parse_problem("P → Q, ∼Q ∴ ∼P"),
                         ("argument", [parse("P → Q"), parse("∼Q")], parse("∼P")))
        self.assertEqual(parse_problem("P ∨ ∼P"), ("sentence", [parse("P ∨ ∼P")], None))
        self.assertEqual(parse_problem("P, Q → P")[0], "set")

    def test_slash_marker_but_not_inside_and_or(self):
        # finding 5: "/\" and "\/" are the ASCII ∧ and ∨
        self.assertEqual(parse_problem("P /\\ Q"), ("sentence", [parse("P ∧ Q")], None))
        self.assertEqual(parse_problem("P \\/ Q"), ("sentence", [parse("P ∨ Q")], None))
        self.assertEqual(parse_problem("P /\\ Q / P"), ("argument", [parse("P ∧ Q")], Atom("P")))
        self.assertEqual(parse_problem("P \\/ Q, ∼P / Q"),
                         ("argument", [parse("P ∨ Q"), parse("∼P")], Atom("Q")))
        self.assertEqual(parse_problem("P → Q, P/Q")[0], "argument")

    def test_therefore_word(self):
        self.assertEqual(parse_problem("P → Q, P therefore Q"),
                         ("argument", [parse("P → Q"), Atom("P")], Atom("Q")))
        self.assertEqual(parse_problem("P THEREFORE Q")[0], "argument")

    def test_one_marker_only(self):
        for text in ["P ∴ Q ∴ R", "P / Q / R", "P ∴ Q / R", "P therefore Q ∴ R"]:
            with self.assertRaises(ParseError, msg=text):
                parse_problem(text)

    def test_empty_fields_are_errors(self):
        for text in ["P,,Q", ",P", "P,", "P, ,Q", "P,,Q ∴ R", "P, ∴ R", ", ∴ R"]:
            with self.assertRaises(ParseError, msg=text) as cm:
                parse_problem(text)
            self.assertIn("comma", cm.exception.message)
        for text in ["", "   ", "P ∴", "∴"]:
            with self.assertRaises(ParseError, msg=text):
                parse_problem(text)

    def test_sentence_letters_only_are_allowed(self):
        self.assertEqual(parse_problem("P"), ("sentence", [Atom("P")], None))
        self.assertEqual(parse_problem("P ∴ Q"), ("argument", [Atom("P")], Atom("Q")))
        self.assertEqual(parse_problem("P, Q")[0], "set")

    def test_no_premises_is_still_an_argument(self):
        self.assertEqual(parse_problem("∴ P ∨ ∼P"), ("argument", [], parse("P ∨ ∼P")))

    def test_bracket_mismatch_in_a_problem(self):
        with self.assertRaises(ParseError):
            parse_problem("[P ∧ Q) ∴ P")


def size_check(text):
    kind, formulas, conclusion = parse_problem(text)
    everything = formulas + ([conclusion] if conclusion is not None else [])
    check_problem_size(formulas, conclusion, sem.letters_of(everything))


class ProblemSize(unittest.TestCase):
    """Round 2, issue 5: a typed problem is bounded before any grid is built."""

    def test_limits(self):
        self.assertEqual((MAX_SENTENCES, MAX_CELLS), (6, 400))

    def test_six_sentences_are_allowed_and_seven_are_not(self):
        size_check("P, Q, R, P → Q, Q → R ∴ P → R")                  # 6 in all
        size_check(", ".join(["P"] * 6))
        with self.assertRaises(ProblemTooLarge) as cm:
            size_check(", ".join(["P"] * 7))
        self.assertIn("6", str(cm.exception))
        with self.assertRaises(ProblemTooLarge):
            size_check("P, Q, R, P → Q, Q → R, R → P ∴ P")           # 6 premises and a conclusion

    def test_the_review_example_is_refused(self):
        text = ",".join(["P↔Q∧R∧S"] * 1000)                           # 48,000 cells
        with self.assertRaises(ProblemTooLarge) as cm:
            size_check(text)
        self.assertIn("6", str(cm.exception))

    def test_cell_limit_is_on_rows_times_connectives(self):
        # four letters: 16 rows; 25 connectives = 400 cells
        formula = " ∧ ".join(["P", "Q", "R", "S"] * 6 + ["P"])
        self.assertEqual(len(formula.split(" ∧ ")) - 1, 24)
        size_check(formula + " ∧ P")                                   # 25 connectives, 400 cells
        with self.assertRaises(ProblemTooLarge) as cm:
            size_check(formula + " ∧ P ∧ P")                           # 26 connectives, 416 cells
        self.assertIn("416", str(cm.exception))
        self.assertIn("400", str(cm.exception))
        size_check("P ∧ Q ∧ R ∧ S ∧ P ∧ Q ∧ R ∧ S ∧ P ∧ Q ∧ R ∧ S ∧ P")  # fewer letters, fewer rows

    def test_a_sentence_letter_alone_has_no_cells(self):
        size_check("P, Q, R, S")


class Headings(unittest.TestCase):
    def test_ordinals(self):
        self.assertEqual([ordinal(n) for n in (1, 2, 3, 4, 11, 12, 13, 21, 22, 23, 101, 111)],
                         ["1st", "2nd", "3rd", "4th", "11th", "12th", "13th", "21st", "22nd", "23rd",
                          "101st", "111th"])

    def test_repeated_parts_show_where_they_stand(self):
        heads = column_headings(parse("(P ∧ Q) ↔ (P ∧ Q)"))        # displayed: ∧ ↔ ∧; columns: ∧ ∧ ↔
        self.assertEqual([h["index"] for h in heads], [1, 3, 2])
        self.assertEqual([h["text"] for h in heads],
                         ["P ∧ Q · 1st", "P ∧ Q · 3rd", "P ∧ Q ↔ P ∧ Q"])
        self.assertEqual([h["description"] for h in heads],
                         ["1st connective in the sentence: ∧", "3rd connective in the sentence: ∧",
                          "2nd connective in the sentence: ↔"])

    def test_distinct_headings_stay_plain_but_still_carry_the_place(self):
        heads = column_headings(parse("∼(P ∨ ∼Q)"))
        self.assertEqual([h["text"] for h in heads], ["∼Q", "P ∨ ∼Q", "∼(P ∨ ∼Q)"])
        self.assertEqual([h["description"] for h in heads],
                         ["3rd connective in the sentence: ∼", "2nd connective in the sentence: ∨",
                          "1st connective in the sentence: ∼"])
        self.assertEqual(column_headings(parse("P")), [])

    def test_headings_are_unique_within_a_sentence(self):
        for text in ["(P ∧ Q) ↔ (P ∧ Q)", "∼∼(P ∧ Q) ∨ ∼∼(P ∧ Q)", "(P → Q) ∧ (P → Q) ∧ (P → Q)",
                     "∼P ∨ ∼P", "∼(∼P ∧ ∼P) → ∼(∼P ∧ ∼P)"]:
            texts = [h["text"] for h in column_headings(parse(text))]
            self.assertEqual(len(set(texts)), len(texts), text)


if __name__ == "__main__":
    unittest.main()
