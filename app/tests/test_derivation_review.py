"""Tests for the fixes from the derivation-checker review (reviews/gate3c_derivation.report.md),
numbered as the decisions taken on it (items 1-8)."""

import json
import os
import pathlib
import unittest
from unittest import mock

from phl245.logic import derivation
from phl245.logic.derivation import Options, check
from phl245.logic.syntax import parse

FIXTURE = os.path.join(os.path.dirname(__file__), "fixtures", "board_derivations.json")


def run(premises, conclusion, lines, **opts):
    return check([parse(p) for p in premises], parse(conclusion), lines, Options(**opts))


def bad(rep):
    return [(r.number, r.message) for r in rep.lines if not r.ok]


class Item1RepeatedPremiseOnClosingRow(unittest.TestCase):
    def test_premise_repeated_in_on_a_blank_closing_row(self):
        rep = run(["P", "∼P"], "Q", [("Show Q", ""), ("", "pr1 r pr2 id")])
        self.assertTrue(rep.complete, bad(rep))
        rep = run(["P", "∼P"], "Q", [("Show Q", ""), ("∼Q", "aid"), ("", "pr2 pr1 r id")])
        self.assertTrue(rep.complete, bad(rep))
        rep = run(["P", "∼P"], "Q", [("Show Q", ""), ("", "pr1 r pr2 r id")])
        self.assertTrue(rep.complete, bad(rep))

    def test_no_exception_escapes_check(self):
        with mock.patch.object(derivation, "chain_notes", side_effect=RuntimeError("boom")):
            rep = run(["P→Q", "P"], "Q", [("Show Q", ""), ("Q", "pr1 pr2 mp dd")])
        self.assertFalse(rep.complete)
        self.assertFalse(rep.lines[1].ok)
        self.assertIn("could not read this line", rep.lines[1].message)
        self.assertNotIn(1, rep.cancelled)          # the failed line left no trace

    def test_odd_inputs_never_raise(self):
        for ftext, jtext in [("", "pr1 r pr9 id"), ("P", "pr0"), ("", "r id"), ("P", "pr 0 id"),
                             ("(((", "1 r"), ("P", "ass ass"), ("", "0 r 0 r 0 r dd"),
                             ("P", "1 2 3 4 5 6 7 8 9 10 11 12 13 adj adj adj"), (None, None)]:
            rep = run(["P", "∼P"], "Q", [("Show Q", ""), (ftext, jtext)])
            self.assertFalse(rep.complete, (ftext, jtext))


class Items2And3CombinedLines(unittest.TestCase):
    def test_intermediate_add_from_the_textbook(self):
        # Parsons ch2 §6, "a more highly abbreviated derivation"
        rep = run(["P∧Q", "R→∼Q", "S∨∼R→T"], "T∧P",
                  [("Show T∧P", ""), ("∼R", "pr1 s dn pr2 mt"), ("T", "2 add pr3 mp"),
                   ("T∧P", "pr1 s 3 adj dd")])
        self.assertTrue(rep.complete, bad(rep))

    def test_intermediate_add_takes_its_disjunction_from_the_line(self):
        # from a cited line
        rep = run(["∼R", "S∨∼R→T"], "T", [("Show T", ""), ("S∨∼R→T", "pr2"), ("T", "pr1 add 2 mp dd")])
        self.assertTrue(rep.complete, bad(rep))
        # from the line's own sentence
        rep = run(["∼R", "Q"], "(S∨∼R)∧Q", [("Show (S∨∼R)∧Q", ""), ("(S∨∼R)∧Q", "pr1 add pr2 adj dd")])
        self.assertTrue(rep.complete, bad(rep))
        # the wrong disjunct for the conditional cited
        rep = run(["∼R", "S∨R→T"], "T", [("Show T", ""), ("T", "pr1 add pr2 mp dd")])
        self.assertFalse(rep.lines[1].ok)

    def test_two_separate_inputs(self):
        rep = run(["P∧Q", "R∧S"], "P∧R", [("Show P∧R", ""), ("P∧R", "pr1 sl pr2 sl adj dd")])
        self.assertTrue(rep.complete, bad(rep))
        rep = run(["P∧Q", "R∧S"], "P∧R", [("Show P∧R", ""), ("P∧R", "pr1 sr pr2 sl adj dd")])
        self.assertFalse(rep.lines[1].ok)

    def test_citation_waits_through_two_unary_rules(self):
        rep = run(["R→∼P", "P∧Q"], "∼R", [("Show ∼R", ""), ("∼R", "pr1 pr2 sl dn mt dd")])
        self.assertTrue(rep.complete, bad(rep))

    def test_lecturer_forms(self):
        rep = run(["P→∼Q", "Q"], "∼P", [("Show ∼P", ""), ("Q", "pr2"), ("P→∼Q", "pr1"),
                                         ("∼P", "3 2 dn mt dd")])
        self.assertTrue(rep.complete, bad(rep))
        rep = run(["P∧Q", "P→R"], "R", [("Show R", ""), ("P∧Q", "pr1"), ("P→R", "pr2"), ("R", "2 s 3 mp dd")])
        self.assertTrue(rep.complete, bad(rep))
        rep = run(["W∧∼R", "T∨∼W"], "T", [("Show T", ""), ("T", "pr1 s dn pr2 mtp dd")])
        self.assertTrue(rep.complete, bad(rep))
        rep = run(["S", "∼Z"], "T→S∧∼Z", [("Show T→S∧∼Z", ""), ("T", "ass cd"), ("S", "pr1"), ("∼Z", "pr2"),
                                         ("S∧∼Z", "3 4 adj cd")])
        self.assertTrue(rep.complete, bad(rep))

    def test_every_citation_and_result_must_be_used(self):
        rep = run(["P→Q", "P", "R"], "Q", [("Show Q", ""), ("Q", "pr1 pr2 pr3 mp dd")])
        self.assertFalse(rep.lines[1].ok)
        self.assertIn("needs 2", rep.lines[1].message)
        rep = run(["P→Q", "P", "R"], "Q", [("Show Q", ""), ("Q", "pr1 pr2 mp pr3 dn dd")])
        self.assertFalse(rep.lines[1].ok)
        self.assertIn("left", rep.lines[1].message)
        rep = run(["P→Q", "P"], "Q", [("Show Q", ""), ("Q", "pr1 pr2 mp dn dn mp dd")])
        self.assertFalse(rep.lines[1].ok)

    def test_limits(self):
        many = " ".join(["pr1"] * 13) + " adj"
        rep = run(["P"], "P", [("Show P", ""), ("P", many)])
        self.assertFalse(rep.lines[1].ok)
        self.assertIn("at most", rep.lines[1].message)
        rep = run(["P"], "P", [("Show P", ""), ("P", "pr1" + " dn" * 9)])
        self.assertIn("at most", rep.lines[1].message)
        rep = run(["P"], "P", [("Show P", ""), ("P", "pr1" + " dn" * 8 + " dd")])
        self.assertTrue(rep.complete, bad(rep))

    def test_board_fixtures_unchanged(self):
        # exactly the outcome the fixture records, with the problems' own settings as well
        problems = {p["id"]: p for p in json.loads(pathlib.Path(
            "phl245/content/derivations.json").read_text(encoding="utf-8"))["problems"]}
        with open(FIXTURE, encoding="utf-8") as f:
            entries = json.load(f)
        for e in entries:
            p = problems.get("dv-" + e["id"])
            if p is None:
                continue
            with self.subTest(e["id"]):
                no = p.get("no", [])
                rep = check([parse(x) for x in e["premises"]], parse(e["conclusion"]),
                            [tuple(line) for line in e["lines"]],
                            Options(rules=p["rules"], allow_ass_id="ass id" not in no,
                                    allow_ass_cd="ass cd" not in no))
                self.assertEqual(rep.complete, e["expect"] == "complete", bad(rep))


class Item4BarePremise(unittest.TestCase):
    def test_bare_pr_line(self):
        rep = run(["S"], "(S→R)→R", [("Show (S→R)→R", ""), ("S→R", "ass cd"), ("S", "pr"), ("R", "2 3 mp cd")])
        self.assertTrue(rep.complete, bad(rep))
        rep = run(["S"], "(S→R)→R", [("Show (S→R)→R", ""), ("S→R", "ass cd"), ("R", "pr")])
        self.assertFalse(rep.lines[2].ok)
        self.assertIn("not one of the premises", rep.lines[2].message)

    def test_bare_pr_then_id_with_a_line(self):
        rep = run(["P", "∼W"], "∼(P→W)", [("Show ∼(P→W)", ""), ("P→W", "ass id"), ("P", "pr"),
                                           ("W", "2 3 mp"), ("∼W", "pr 4 id")])
        self.assertTrue(rep.complete, bad(rep))

    def test_numbered_premise_read_first(self):
        # the lecturer's "Pr 4 DM" (board of k0fK1nfJ3Sk): premise 4, not bare pr and line 4
        rep = run(["P", "Q", "R", "∼(T∧∼R)"], "∼T∨∼∼R", [("Show ∼T∨∼∼R", ""), ("∼T∨∼∼R", "Pr 4 DM dd")])
        self.assertTrue(rep.complete, bad(rep))
        # premise 2 is ∼W, so "pr 2 ..." here is premise 2 even though line 2 exists too
        rep = run(["P", "∼W"], "∼(P→W)", [("Show ∼(P→W)", ""), ("P→W", "ass id"), ("W", "2 pr1 mp"),
                                           ("∼W", "pr 2 3 id")])
        self.assertTrue(rep.complete, bad(rep))

    def test_neither_reading_works(self):
        rep = run(["P", "∼W"], "∼(P→W)", [("Show ∼(P→W)", ""), ("P→W", "ass id"), ("Q", "pr 2 id")])
        self.assertFalse(rep.lines[2].ok)
        self.assertIn("premise 2", rep.lines[2].message)       # the usual reading's complaint
        rep = run(["P"], "P", [("Show P", ""), ("P", "pr mp")])
        self.assertFalse(rep.lines[1].ok)
        self.assertNotIn(1, rep.cancelled)

    def test_failed_first_reading_leaves_no_trace(self):
        # reading 1 (premise 1, then id with line 2) fails; reading 2 (bare pr, line 1? no) fails too
        rep = run(["P"], "Q", [("Show Q", ""), ("∼Q", "aid"), ("P", "pr 1 id")])
        self.assertFalse(rep.lines[2].ok)
        self.assertEqual(rep.cancelled, set())
        self.assertEqual(rep.boxed, set())


class Item5AssumptionRestrictions(unittest.TestCase):
    LINES = [("Show ∼R", ""), ("R", "aid"), ("Q", "pr1 pr3 mp"), ("∼Q", "2 pr2 mp 3 id")]

    def test_ass_id_switched_off(self):
        args = (["P", "R→∼Q", "P→Q"], "∼R", self.LINES)
        self.assertTrue(run(*args).complete)
        rep = run(*args, allow_ass_id=False)
        self.assertFalse(rep.complete)
        self.assertIn("does not allow ass id", rep.lines[1].message)

    def test_ass_cd_switched_off(self):
        lines = [("Show P→P", ""), ("P", "ass cd"), ("", "2 cd")]
        self.assertTrue(run([], "P→P", lines).complete)
        rep = run([], "P→P", lines, allow_ass_cd=False)
        self.assertIn("does not allow ass cd", rep.lines[1].message)

    def test_logic_2010_problem_carries_the_restriction(self):
        data = json.loads(pathlib.Path("phl245/content/derivations.json").read_text(encoding="utf-8"))
        problem = {p["id"]: p for p in data["problems"]}["dv-HDmCo9bbWpA-1"]
        self.assertEqual(problem["no"], ["ass id"])
        for p in data["problems"]:
            self.assertLessEqual(set(p.get("no", [])), {"ass id", "ass cd"}, p["id"])


class Item6NotesInCombinedLines(unittest.TestCase):
    def test_reverse_nb_inside_a_chain(self):
        rep = run(["P↔∼Q", "∼(P↔Q)→R"], "R", [("Show R", ""), ("R", "pr1 nb pr2 mp dd")])
        self.assertTrue(rep.complete, bad(rep))
        self.assertIn("reverse direction of nb", rep.lines[1].note)

    def test_textbook_dm_inside_a_chain(self):
        rep = run(["P∧Q", "∼(∼P∨∼Q)→R"], "R", [("Show R", ""), ("R", "pr1 dm pr2 mp dd")])
        self.assertTrue(rep.complete, bad(rep))
        self.assertIn("textbook form of De Morgan", rep.lines[1].note)

    def test_no_note_for_the_taught_forms(self):
        rep = run(["∼(P↔Q)", "(P↔∼Q)→R"], "R", [("Show R", ""), ("R", "pr1 nb pr2 mp dd")])
        self.assertTrue(rep.complete, bad(rep))
        self.assertEqual(rep.lines[1].note, "")


class Item7Citations(unittest.TestCase):
    def test_absurdly_long_citation(self):
        for just in ["1" * 4301 + " r", "1" * 250 + " r", "pr" + "9" * 200, "9999999 r"]:
            rep = run(["P"], "P", [("Show P", ""), ("P", just)])
            self.assertFalse(rep.lines[1].ok, just[:20])
            self.assertTrue(rep.lines[1].message)

    def test_out_of_range_citations(self):
        for just in ["99 r", "0 r", "pr9", "pr0 r", "2 r", "pr 0 id", "999999 dd"]:
            rep = run(["P"], "P", [("Show P", ""), ("P", just)])
            self.assertFalse(rep.lines[1].ok, just)


class Item8ClosingNeedsALineUnderTheShow(unittest.TestCase):
    def test_bare_premise_cannot_complete_dd_or_cd(self):
        rep = run(["P"], "P", [("Show P", ""), ("", "pr1 dd")])
        self.assertFalse(rep.complete)
        self.assertIn("pr1 r dd", rep.lines[1].message)
        rep = run(["Q"], "P→Q", [("Show P→Q", ""), ("", "pr1 cd")])
        self.assertFalse(rep.complete)
        self.assertIn("pr1 r cd", rep.lines[1].message)

    def test_premise_repeated_in_or_written_out(self):
        self.assertTrue(run(["P"], "P", [("Show P", ""), ("", "pr1 r dd")]).complete)
        self.assertTrue(run(["P"], "P", [("Show P", ""), ("P", "pr1 dd")]).complete)
        self.assertTrue(run(["P"], "P", [("Show P", ""), ("P", "pr dd")]).complete)
        self.assertTrue(run(["Q"], "P→Q", [("Show P→Q", ""), ("Q", "pr1 cd")]).complete)
        self.assertTrue(run(["Q"], "P→Q", [("Show P→Q", ""), ("", "pr1 r cd")]).complete)

    def test_id_keeps_the_premise_exception(self):
        self.assertTrue(run(["P", "∼P"], "Q", [("Show Q", ""), ("", "pr1 pr2 id")]).complete)


class TextbookWorkedDerivations(unittest.TestCase):
    """Worked derivations from sources/parsons, entered as printed ('~' as there). The review found
    these rejected. Not entered: the RT4/RT6 example of ch2 §7 (numbered theorem rules are outside the
    app, rules_spec §5) and the two-input sc example of ch2 §8, which is misprinted (it closes
    "Show R→(R→Q)" with Q)."""

    def done(self, premises, conclusion, lines):
        rep = run(premises, conclusion, lines)
        self.assertTrue(rep.complete, bad(rep))
        return rep

    def test_ch1_dd_on_a_separate_line(self):          # chap1.txt, about line 776
        self.done(["P→(W→T)", "~P→T", "~T"], "~W",
                  [("Show ~W", ""), ("~T", "pr"), ("~P→T", "pr"), ("~~P", "2 3 mt"), ("P", "4 dn"),
                   ("P→(W→T)", "pr"), ("W→T", "5 6 mp"), ("~T", "pr"), ("~W", "7 8 mt"), ("", "9 dd")])

    def test_ch1_dd_written_on_the_line(self):          # chap1.txt, about line 761
        self.done(["P→(W→T)", "~P→T", "~T"], "~W",
                  [("Show ~W", ""), ("~T", "pr"), ("~P→T", "pr"), ("~~P", "2 3 mt"), ("P", "4 dn"),
                   ("P→(W→T)", "pr"), ("W→T", "5 6 mp"), ("~T", "pr"), ("~W", "7 8 mt dd")])

    def test_ch1_dd_for_not_q(self):                    # chap1.txt, about line 817
        self.done(["Q→~S", "V→X", "~V→S", "~X"], "~Q",
                  [("Show ~Q", ""), ("V→X", "pr"), ("~X", "pr"), ("~V", "2 3 mt"), ("~V→S", "pr"),
                   ("S", "4 5 mp"), ("~~S", "6 dn"), ("Q→~S", "pr"), ("~Q", "7 8 mt dd")])

    def test_ch1_cd(self):                              # chap1.txt, about line 1007
        self.done(["R→~S", "~S→~T", "W→T"], "R→~W",
                  [("Show R→~W", ""), ("R", "ass cd"), ("R→~S", "pr"), ("~S", "2 3 mp"), ("~S→~T", "pr"),
                   ("~T", "4 5 mp"), ("W→T", "pr"), ("~W", "6 7 mt cd")])

    def test_ch1_cd_short(self):                        # chap1.txt, about line 1031
        self.done(["S"], "(S→R)→R", [("Show (S→R)→R", ""), ("S→R", "ass cd"), ("S", "pr"), ("R", "2 3 mp cd")])

    def test_ch1_id_with_pr_4_id(self):                 # chap1.txt, about line 1204
        self.done(["P", "~W"], "~(P→W)",
                  [("Show ~(P→W)", ""), ("P→W", "ass id"), ("P", "pr"), ("W", "2 3 mp"), ("~W", "pr 4   id")])

    def test_ch1_id_for_s(self):                        # chap1.txt, about line 1235
        lines = [("Show S", ""), ("~S", "ass id"), ("U→S", "pr"), ("~U", "2 3 mt"), ("~U→S", "pr")]
        self.done(["U→S", "~U→S"], "S", lines + [("S", "4 5 mp 2 id")])
        # postponed form; the text file prints the citation as "26" (spacing lost), entered as "2 6"
        self.done(["U→S", "~U→S"], "S", lines + [("S", "4 5 mp"), ("", "2 6     id")])

    def test_ch1_id_for_not_p(self):                    # chap1.txt, about line 1320
        self.done(["P→(T→Z)", "T", "Z→~P"], "~P",
                  [("Show ~P", ""), ("P", "ass id"), ("P → (T→Z)", "pr"), ("T→Z", "2 3 mp"), ("T", "pr"),
                   ("Z", "4 5 mp"), ("Z → ~P", "pr"), ("~P", "6 7 mp 2 id")])

    def test_ch1_subderivation(self):                   # chap1.txt, about line 1430
        self.done(["~(R→Q)→P", "P→(~Q→Q)", "~Q"], "~R",
                  [("Show ~R", ""), ("Show ~(~Q→Q)", ""), ("~Q→Q", "ass id"), ("~Q", "pr"),
                   ("Q", "3 4 mp 4 id"), ("P → (~Q→Q)", "pr"), ("~P", "2 6 mt"), ("~(R→Q) → P", "pr"),
                   ("~~(R→Q)", "7 8 mt"), ("R→Q", "9 dn"), ("~Q", "pr"), ("~R", "10 11 mt dd")])

    def test_ch1_nested_cd(self):                       # chap1.txt, about line 1519
        self.done(["(P→~Q)→(R→S)", "Q→~P", "T→R"], "T→S",
                  [("Show T→S", ""), ("T", "ass cd"), ("Show P→~Q", ""), ("P", "ass cd"), ("~~P", "4 dn"),
                   ("Q→~P", "pr"), ("~Q", "5 6 mt cd"), ("(P→~Q) → (R→S)", "pr"), ("R→S", "3 8 mp"),
                   ("T→R", "pr"), ("R", "2 10 mp"), ("S", "9 11 mp cd")])

    def test_ch2_abbreviated_dn(self):                  # chap2.txt, about line 963
        self.done(["P", "~Q → ~P", "Q→R"], "R",
                  [("Show R", ""), ("~~Q", "pr1 dn pr2 mt"), ("R", "2 dn pr3 mp dd")])

    def test_ch2_highly_abbreviated(self):              # chap2.txt, about line 975
        self.done(["P∧Q", "R → ~Q", "S∨~R → T"], "T∧P",
                  [("Show T ∧ P", ""), ("~R", "pr1 s dn pr2 mt"), ("T", "2 add pr3 mp"),
                   ("T∧P", "pr1 s 3 adj   dd")])

    def test_ch2_forward_nb(self):                      # chap2.txt, about line 1556
        self.done(["~(P↔Q)", "~Q"], "P",
                  [("Show P", ""), ("~(P ↔ Q)", "pr"), ("P ↔ ~Q", "2 nb"), ("~Q → P", "3 bc"),
                   ("P", "4 pr2 mp     dd")])

    def test_ch2_reverse_nb_has_its_note(self):         # chap2.txt, about line 1575
        rep = self.done(["P → (R↔Q)", "R → ~Q", "S→Q", "~R → S"], "~P",
                        [("Show ~P", ""), ("Show ~Q → R", ""), ("~Q", "ass cd"), ("~S", "3 pr3 mt"),
                         ("~~R", "4 pr4 mt"), ("R", "5 dn cd"), ("R ↔ ~Q", "pr2 2 cb"), ("~(R↔Q)", "7 nb"),
                         ("~P", "8 pr1 mt     dd")])
        self.assertIn("reverse direction of nb", rep.lines[7].note)


if __name__ == "__main__":
    unittest.main()
