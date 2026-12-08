import unittest

from phl245.logic.derivation import Options, check, read_justification, rule_gives, Bad
from phl245.logic.syntax import parse


def run(premises, conclusion, lines, **opts):
    return check([parse(p) for p in premises], parse(conclusion), lines, Options(**opts))


# Read from the board in the lecturer's video "All Rules 1" (k0fK1nfJ3Sk), final frame.
ALL_RULES_1 = (
    ["∼(∼Z↔Q)", "T∨∼W", "(T→S∧∼Z)→∼(W→R)", "∼(T∧∼R)"], "P→(Q∨∼S)",
    [("Show P→(Q∨∼S)", ""), ("∼(P→(Q∨∼S))", "AID"), ("P∧∼(Q∨∼S)", "2 NC"), ("P", "3 S"),
     ("∼(Q∨∼S)", "3 S"), ("∼Q∧∼∼S", "5 DM"), ("∼Z↔∼Q", "Pr1 NB"), ("∼T∨∼∼R", "Pr4 DM"),
     ("∼Q→∼Z", "7 BC"), ("∼Z", "6 S 9 MP"), ("Show T→S∧∼Z", ""), ("T", "ASS CD"),
     ("S", "6 S DN"), ("S∧∼Z", "13 10 ADJ CD"), ("∼(W→R)", "11 P3 MP"), ("W∧∼R", "15 NC"),
     ("T", "16 S DN P2 MTP"), ("∼∼R", "17 DN 8 MTP"), ("∼R", "16 S 18 ID")])


class Lecture(unittest.TestCase):
    def test_all_rules_1_from_the_board(self):
        rep = run(*ALL_RULES_1)
        self.assertEqual([(r.number, r.message) for r in rep.lines if not r.ok], [])
        self.assertTrue(rep.complete)
        self.assertEqual(rep.cancelled, {1, 11})
        self.assertEqual(rep.lines[13].closes, 11)

    def test_basic_rules_only_rejects_derived(self):
        rep = run(*ALL_RULES_1, rules="basic")
        self.assertFalse(rep.lines[2].ok)
        self.assertIn("derived", rep.lines[2].message)

    def test_one_rule_per_line_option(self):
        rep = run(*ALL_RULES_1, combined=False)
        self.assertFalse(rep.lines[9].ok)


# Read from the board in "Contradiction Generators" (Ru-q3WycDro); see research/frames/Ru-q3WycDro.md
class PremiseLines(unittest.TestCase):
    def test_premise_written_out_without_a_rule(self):
        rep = run(["P", "∼P"], "Q", [("Show Q", ""), ("∼Q", "aid"), ("P", "P1"), ("∼P", "P2 3 ID")])
        self.assertTrue(rep.complete, [r.message for r in rep.lines])
        rep = run(["P", "∼P"], "Q", [("Show Q", ""), ("∼Q", "aid"), ("Q", "P1")])
        self.assertFalse(rep.lines[2].ok)


class LectureConventions(unittest.TestCase):
    def test_typed_sample_closes_with_bare_id(self):
        # research/frames/6OoV1YyMP-Y.md, board 1 (typed)
        rep = run(["P→Q", "R→∼Q", "∼R→∼P"], "∼P",
                  [("Show ∼P", ""), ("P", "ass id"), ("Q", "2 pr1 mp"), ("∼∼Q", "3 dn"),
                   ("∼R", "4 pr2 mt"), ("∼P", "5 pr3 mp id")])
        self.assertTrue(rep.complete, [r.message for r in rep.lines])

    def test_bare_id_needs_a_contradicting_line(self):
        rep = run(["P"], "Q→P", [("Show Q→P", ""), ("Q", "ass cd"), ("P", "pr1 r id")])
        self.assertFalse(rep.lines[2].ok)

    def test_assumption_after_other_lines(self):
        lines = [("Show P→Q", ""), ("Q", "pr1 r"), ("P", "acd"), ("", "2 cd")]
        self.assertTrue(run(["Q"], "P→Q", lines).complete)
        self.assertFalse(run(["Q"], "P→Q", lines, assumption_right_after_show=True).lines[2].ok)

    def test_citation_for_the_next_rule_written_first(self):
        rep = run(["P→∼Q", "Q"], "∼P", [("Show ∼P", ""), ("∼P", "pr1 pr2 dn mt dd")])
        self.assertTrue(rep.complete, [r.message for r in rep.lines])

    def test_sided_simplification(self):
        ok = run(["P∧Q"], "Q", [("Show Q", ""), ("Q.", "pr1 sr dd")])
        self.assertTrue(ok.complete, [r.message for r in ok.lines])
        self.assertFalse(run(["P∧Q"], "Q", [("Show Q", ""), ("Q", "pr1 sl dd")]).lines[1].ok)
        self.assertTrue(run(["P∧Q", "P→R"], "R", [("Show R", ""), ("R", "pr1 sl pr2 mp dd")]).complete)
        self.assertFalse(run(["P∧Q", "P→R"], "R", [("Show R", ""), ("R", "pr1 sr pr2 mp dd")]).lines[1].ok)

    def test_repeat_before_closing_on_a_formula_line(self):
        lines = [("Show ∼P→Q", ""), ("∼P", "ass cd"), ("Show Q", ""), ("∼Q", "ass id"),
                 ("P", "pr1 r 2 r id"), ("", "3 cd")]
        rep = run(["P"], "∼P→Q", lines)
        self.assertTrue(rep.complete, [r.message for r in rep.lines])

    def test_repeated_line_cited_second(self):
        lines = [("Show ∼P→Q", ""), ("∼P", "ass cd"), ("Show Q", ""), ("∼Q", "ass id"),
                 ("P", "pr1 r"), ("", "5 2 r id"), ("", "3 cd")]
        rep = run(["P"], "∼P→Q", lines)
        self.assertTrue(rep.complete, [r.message for r in rep.lines])


class Structure(unittest.TestCase):
    def test_direct(self):
        rep = run(["P→Q", "P"], "Q", [("Show Q", ""), ("Q", "pr1 pr2 mp dd")])
        self.assertTrue(rep.complete)

    def test_separate_closing_line(self):
        rep = run(["P→Q", "P"], "Q", [("Show Q", ""), ("Q", "pr1 pr2 mp"), ("", "2 dd")])
        self.assertTrue(rep.complete, rep.lines[-1].message)

    def test_first_show_must_be_conclusion(self):
        rep = run(["P"], "P", [("Show Q", "")])
        self.assertFalse(rep.lines[0].ok)

    def test_incomplete(self):
        rep = run(["P→Q", "P"], "Q", [("Show Q", ""), ("Q", "pr1 pr2 mp")])
        self.assertTrue(rep.ok)
        self.assertFalse(rep.complete)

    def test_uncancelled_show_cannot_be_cited(self):
        rep = run(["P"], "P→P", [("Show P→P", ""), ("P", "ass cd"), ("Show P", ""), ("P", "3 r")])
        self.assertFalse(rep.lines[3].ok)
        self.assertIn("not cancelled", rep.lines[3].message)

    def test_boxed_line_not_available(self):
        rep = run(["P", "Q"], "P∧Q", [("Show P∧Q", ""), ("Show P", ""), ("P", "pr1 r dd"),
                                      ("P∧Q", "3 pr2 adj dd")])
        self.assertFalse(rep.lines[3].ok)
        self.assertIn("closed box", rep.lines[3].message)
        rep = run(["P", "Q"], "P∧Q", [("Show P∧Q", ""), ("Show P", ""), ("P", "pr1 r dd"),
                                      ("P∧Q", "2 pr2 adj dd")])
        self.assertTrue(rep.complete)

    def test_id_lines_must_be_under_current_show(self):
        lines = [("Show ∼P→Q", ""), ("∼P", "ass cd"), ("Show Q", ""), ("∼Q", "ass id"),
                 ("P", "pr1 r"), ("", "2 5 id"), ("", "3 cd")]
        rep = run(["P"], "∼P→Q", lines)
        self.assertFalse(rep.lines[5].ok)
        self.assertIn("repetition", rep.lines[5].message)
        lines[5] = ("", "2 r 5 id")
        rep = run(["P"], "∼P→Q", lines)
        self.assertTrue(rep.complete, [r.message for r in rep.lines])

    def test_premises_need_no_repeat_for_id(self):
        rep = run(["P", "∼P"], "Q", [("Show Q", ""), ("∼Q", "ass id"), ("", "pr1 pr2 id")])
        self.assertTrue(rep.complete, rep.lines[-1].message)

    def test_assumptions(self):
        rep = run([], "P→P", [("Show P→P", ""), ("Q", "ass cd")])
        self.assertFalse(rep.lines[1].ok)
        rep = run([], "∼P→∼P", [("Show ∼P→∼P", ""), ("∼P", "ass cd"), ("", "2 cd")])
        self.assertTrue(rep.complete)
        rep = run(["P"], "∼∼P", [("Show ∼∼P", ""), ("∼P", "ass id"), ("", "2 pr1 id")])
        self.assertTrue(rep.complete)
        rep = run(["P"], "∼∼P", [("Show ∼∼P", ""), ("P", "pr1 r"), ("∼P", "ass id")],
                  assumption_right_after_show=True)
        self.assertFalse(rep.lines[2].ok)

    def test_nothing_after_completion(self):
        rep = run(["P"], "P", [("Show P", ""), ("P", "pr1 r dd"), ("P", "pr1 r")])
        self.assertFalse(rep.lines[2].ok)


class Rules(unittest.TestCase):
    def gives(self, rule, inputs, target):
        return rule_gives(rule, [parse(i) for i in inputs], parse(target))

    def test_basic(self):
        self.assertTrue(self.gives("mp", ["P", "P→Q"], "Q"))
        self.assertTrue(self.gives("mt", ["P→∼R", "∼∼R"], "∼P"))
        self.assertFalse(self.gives("mt", ["P→∼R", "R"], "∼P"))
        self.assertTrue(self.gives("dn", ["P"], "∼∼P"))
        self.assertFalse(self.gives("dn", ["P↔∼∼Q"], "P↔Q"))
        self.assertTrue(self.gives("s", ["P∧Q"], "Q"))
        self.assertTrue(self.gives("adj", ["P", "Q"], "Q∧P"))
        self.assertTrue(self.gives("add", ["P"], "Q∨P"))
        self.assertFalse(self.gives("add", ["P"], "Q∨R"))
        self.assertTrue(self.gives("mtp", ["P∨Q", "∼Q"], "P"))
        self.assertFalse(self.gives("mtp", ["∼P∨Q", "P"], "Q"))
        self.assertTrue(self.gives("bc", ["P↔Q"], "Q→P"))
        self.assertTrue(self.gives("cb", ["P→Q", "Q→P"], "Q↔P"))
        self.assertFalse(self.gives("cb", ["P→Q", "P→Q"], "P↔Q"))

    def test_derived(self):
        self.assertTrue(self.gives("nc", ["∼(P→Q)"], "P∧∼Q"))
        self.assertTrue(self.gives("nc", ["P∧∼Q"], "∼(P→Q)"))
        self.assertTrue(self.gives("nb", ["∼(∼Z↔Q)"], "∼Z↔∼Q"))
        self.assertFalse(self.gives("nb", ["∼(P↔Q)"], "∼P↔Q"))
        self.assertTrue(self.gives("dm", ["∼(Q∨∼S)"], "∼Q∧∼∼S"))
        self.assertFalse(self.gives("dm", ["∼(Q∨∼S)"], "∼Q∧S"))
        self.assertTrue(self.gives("dm", ["P∧Q"], "∼(∼P∨∼Q)"))
        self.assertTrue(self.gives("sc", ["P∨Q", "P→R", "Q→R"], "R"))
        self.assertTrue(self.gives("sc", ["∼P→R", "P→R"], "R"))
        self.assertTrue(self.gives("cdj", ["P→Q"], "∼P∨Q"))
        self.assertTrue(self.gives("cdj", ["P∨Q"], "∼P→Q"))
        self.assertTrue(self.gives("cdj", ["∼P→Q"], "P∨Q"))

    def test_sound(self):
        """Every result of every rule, on many inputs, is a truth-table consequence of its inputs."""
        import random
        from phl245.logic import semantics as sem
        from phl245.logic.derivation import ARITY, all_results
        from phl245.logic.generate import random_formula
        rng = random.Random(7)
        pool = [random_formula(rng, ["P", "Q", "R"], 3) for _ in range(250)]
        pool += [parse(s) for s in ["∼(P→Q)", "∼(P↔Q)", "∼(P∧Q)", "∼(∼P∨∼Q)", "P↔∼Q", "∼P→Q",
                                    "P→Q", "Q→P", "P∨Q", "P→R", "Q→R", "∼P→R", "∼∼P", "P∧∼Q"]]
        checked = 0
        for rule, arities in ARITY.items():
            if rule == "add":
                continue
            for n in arities:
                for _ in range(4000 if n > 1 else 600):
                    inputs = [rng.choice(pool) for _ in range(n)]
                    for out in all_results(rule, inputs):
                        checked += 1
                        self.assertTrue(sem.is_valid(inputs, out), (rule, inputs, out))
        self.assertGreater(checked, 500)


class Problems(unittest.TestCase):
    def test_every_bundled_problem_is_valid_and_well_formed(self):
        import json, pathlib
        from phl245.logic import semantics as sem
        data = json.loads(pathlib.Path("phl245/content/derivations.json").read_text(encoding="utf-8"))
        ids = [p["id"] for p in data["problems"]]
        self.assertEqual(len(ids), len(set(ids)))
        from phl245.logic.syntax import is_sentential
        from tests.predicate_oracle import countermodel
        boards = json.loads(pathlib.Path("tests/fixtures/board_derivations_predicate.json")
                            .read_text(encoding="utf-8"))
        for p in data["problems"]:
            premises = [parse(x) for x in p["premises"]]
            conclusion = parse(p["conclusion"])
            if all(is_sentential(f) for f in premises + [conclusion]):
                self.assertTrue(sem.is_valid(premises, conclusion), p["id"])
                self.assertNotIn("unit", p, p["id"])
            else:
                # predicate logic (Units 6 and 8): valid because a board derivation of exactly this
                # argument checks complete under the problem's own rules, and no small model refutes it
                self.assertIn(p.get("unit"), (6, 8), p["id"])
                self.assertEqual(p["source"], "lecture", p["id"])
                proofs = [e for e in boards if e["expect"] == "complete"
                          and [parse(x) for x in e["premises"]] == premises
                          and parse(e["conclusion"]) == conclusion]
                self.assertTrue(proofs, p["id"])
                self.assertTrue(any(check(premises, conclusion, [tuple(x) for x in e["lines"]],
                                          Options(rules=p["rules"])).complete for e in proofs), p["id"])
                self.assertIsNone(countermodel(premises, conclusion), p["id"])
            self.assertIn(p["rules"], ("basic", "all"))
            self.assertIn(p["source"], ("app", "lecture"))
            if p["source"] == "lecture":
                self.assertTrue(p.get("title"))


class Justification(unittest.TestCase):
    def test_reading(self):
        steps = read_justification("16 S DN P2 MTP")
        self.assertEqual([(s.refs, s.rule) for s in steps],
                         [([16], "s"), ([], "dn"), ([("pr", 2)], "mtp")])
        self.assertEqual(read_justification("AID")[0].rule, "ass id")
        self.assertEqual(read_justification("ass cd")[0].rule, "ass cd")
        self.assertEqual(read_justification("premise 3, 4 mp")[0].refs, [("pr", 3), 4])
        self.assertEqual(read_justification("P3")[0].rule, "pr")
        for bad in ["", "3 4", "3 xyz", "pr mp", "3"]:
            with self.assertRaises(Bad):
                read_justification(bad)


if __name__ == "__main__":
    unittest.main()
