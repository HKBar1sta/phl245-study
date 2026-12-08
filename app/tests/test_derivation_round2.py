"""Tests for the fixes from the second-round review of the derivation checker
(reviews/gate3d_derivation_round2.report.md): C1 the search on a combined line, C2 a premise written
out and a repeat for the closing on the same row."""

import os
import subprocess
import sys
import time
import unittest
from unittest import mock

from phl245.logic import derivation
from phl245.logic.derivation import Options, check, read_justification
from phl245.logic.syntax import parse

APP = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def run(premises, conclusion, lines, **opts):
    return check([parse(p) for p in premises], parse(conclusion), lines, Options(**opts))


def bad(rep):
    return [(r.number, r.message) for r in rep.lines if not r.ok]


EIGHT = "W ∧ (R ∧ (P ∧ Q) ∧ (U ∧ (T ∧ S)) ∧ V)"
EIGHT_LINES = [("Show " + EIGHT, ""),
               (EIGHT, "pr1 pr2 pr3 pr4 pr5 pr6 pr7 pr8 adj adj adj adj adj adj adj dd")]
ADJ7 = "pr1 pr2 pr3 pr4 pr5 pr6 pr7 pr8 adj adj adj adj adj adj adj dd"

_CHILD = """
import json, sys
from phl245.logic.derivation import Options, check
from phl245.logic.syntax import parse
premises, conclusion, lines = json.loads(sys.stdin.read())
rep = check([parse(p) for p in premises], parse(conclusion), [tuple(x) for x in lines], Options())
print(json.dumps([rep.complete, [r.message for r in rep.lines]]))
"""


def in_child(seed: int, premises, conclusion, lines):
    import json
    env = dict(os.environ, PYTHONHASHSEED=str(seed), PYTHONPATH=APP)
    out = subprocess.run([sys.executable, "-W", "ignore", "-c", _CHILD], input=json.dumps(
        [premises, conclusion, lines]), capture_output=True, text=True, cwd=APP, env=env, timeout=120)
    assert out.returncode == 0, out.stderr
    return json.loads(out.stdout)


class C1CombinedLineSearch(unittest.TestCase):
    def test_eight_premise_adjunction_is_accepted_whatever_the_hash_seed(self):
        for seed in (1, 2, 3, 4, 5):
            complete, messages = in_child(seed, list("PQRSTUVW"), EIGHT, EIGHT_LINES)
            self.assertTrue(complete, (seed, messages))

    def test_a_rejection_reads_the_same_whatever_the_hash_seed(self):
        lines = [("Show P∧Q", ""), ("Q∧P∨R", "pr1 pr2 pr3 adj adj dd")]
        seen = {tuple(in_child(seed, ["P", "Q", "R"], "P∧Q", lines)[1]) for seed in (1, 2, 3, 4)}
        self.assertEqual(len(seen), 1)

    def test_eighty_negations_return_quickly_with_a_rejection(self):
        n = "∼" * 80
        began = time.monotonic()
        rep = run([n + x for x in "PQRSTUVW"], "P", [("Show P", ""), ("P", ADJ7)])
        self.assertLess(time.monotonic() - began, 2)
        self.assertFalse(rep.lines[1].ok)
        self.assertFalse(rep.complete)

    def test_work_is_bounded_not_only_the_stored_states(self):
        with mock.patch.object(derivation, "MAX_WORK", 5):
            rep = run(list("PQRSTUVW"), EIGHT, EIGHT_LINES)
        self.assertFalse(rep.lines[1].ok)
        self.assertIn("split it over more lines", rep.lines[1].message)
        # a hard line with the real limit returns promptly and with the same message
        import itertools
        pairs = [f"({a}∧{b})" for a, b in itertools.combinations("PQRSTUVW", 2)]
        target = "Z"
        for p in pairs:
            target = f"({p}∧{target})"
        began = time.monotonic()
        nine = " ".join(f"pr{i}" for i in range(1, 10)) + " adj" * 8 + " dd"
        rep = run(list("PQRSTUVWZ"), target, [("Show " + target, ""), (target, nine)])
        self.assertLess(time.monotonic() - began, 2)
        self.assertFalse(rep.lines[1].ok)

    def test_adjunction_builds_only_what_the_line_can_use(self):
        # the conjunction is the antecedent of a cited conditional
        rep = run(["P∧Q→R", "P", "Q"], "R", [("Show R", ""), ("R", "pr1 pr2 pr3 adj mp dd")])
        self.assertTrue(rep.complete, bad(rep))
        # nc and dm turn the conjunction into a sentence that does not contain it
        rep = run(["P", "∼Q"], "∼(P→Q)", [("Show ∼(P→Q)", ""), ("∼(P→Q)", "pr1 pr2 adj nc dd")])
        self.assertTrue(rep.complete, bad(rep))
        rep = run(["P", "Q"], "∼(∼P∨∼Q)", [("Show ∼(∼P∨∼Q)", ""), ("∼(∼P∨∼Q)", "pr1 pr2 adj dm dd")])
        self.assertTrue(rep.complete, bad(rep))
        # a conjunction that is no use is not built, and the message says so
        rep = run(["P", "Q", "R"], "R", [("Show R", ""), ("R", "pr1 pr2 adj pr3 dn dd")])
        self.assertFalse(rep.lines[1].ok)
        self.assertIn("would give", rep.lines[1].message)

    def test_unsound_readings_stay_rejected(self):
        rep = run(["P", "Q"], "P∧R", [("Show P∧R", ""), ("P∧R", "pr1 pr2 adj dd")])
        self.assertFalse(rep.lines[1].ok)
        rep = run(["P∨Q", "R"], "P∧R", [("Show P∧R", ""), ("P∧R", "pr1 pr2 adj dd")])
        self.assertFalse(rep.lines[1].ok)


class C2PremiseWrittenOutAndRepeatedForTheClosing(unittest.TestCase):
    PREMISES, CONCLUSION = ["∼Q"], "Q→R"

    def proof(self, row4):
        return [("Show Q→R", ""), ("Q", "acd"), ("Show R", ""), row4, ("R", "3 r cd")]

    def test_numbered_premise_then_repeat_then_id(self):
        rep = run(self.PREMISES, self.CONCLUSION, self.proof(("∼Q", "pr1 2 r id")))
        self.assertTrue(rep.complete, bad(rep))
        self.assertEqual(rep.lines[3].closes, 3)

    def test_textbook_bare_pr_then_repeat_then_id(self):
        rep = run(self.PREMISES, self.CONCLUSION, self.proof(("∼Q", "pr 2 r id")))
        self.assertTrue(rep.complete, bad(rep))

    def test_the_spelling_that_already_worked_still_works(self):
        rep = run(self.PREMISES, self.CONCLUSION, self.proof(("∼Q", "pr1 r 2 r id")))
        self.assertTrue(rep.complete, bad(rep))

    def test_it_is_still_checked(self):
        # the sentence must be the premise
        rep = run(self.PREMISES, self.CONCLUSION, self.proof(("Q", "pr1 2 r id")))
        self.assertFalse(rep.lines[3].ok)
        rep = run(self.PREMISES, self.CONCLUSION, self.proof(("Q", "pr 2 r id")))
        self.assertFalse(rep.lines[3].ok)
        # the repeated line must be there, under the show, and available
        rep = run(self.PREMISES, self.CONCLUSION, self.proof(("∼Q", "pr1 9 r id")))
        self.assertFalse(rep.lines[3].ok)
        rep = run(self.PREMISES, self.CONCLUSION, self.proof(("∼Q", "pr1 1 r id")))
        self.assertFalse(rep.lines[3].ok)
        # the two lines must contradict each other
        rep = run(["∼Q", "R"], "Q→R", [("Show Q→R", ""), ("R", "pr2 r"), ("Show R", ""),
                                        ("R", "pr2 2 r id")])
        self.assertFalse(rep.lines[3].ok)
        # a line that is not a premise is no premise
        rep = run(self.PREMISES, self.CONCLUSION, self.proof(("∼Q", "2 3 r id")))
        self.assertFalse(rep.lines[3].ok)

    def test_justification_reading(self):
        p = derivation._parse_tokens(["pr", 2, "r", "id"])
        self.assertTrue(p.bare_pr)
        self.assertEqual((p.brought, p.closing_refs, p.closing), ([2], [], "id"))
        p = derivation._parse_tokens(["pr", 4, "id"])
        self.assertEqual((p.brought, p.closing_refs), ([], [4]))
        for tokens in (["pr", 2, "r"], ["pr", "r", "id"], ["pr", "mp", "id"]):
            with self.assertRaises(derivation.Bad):
                derivation._parse_tokens(tokens)


if __name__ == "__main__":
    unittest.main()
