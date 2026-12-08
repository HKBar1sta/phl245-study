"""Every derivation finished on screen in the Unit 6 and Unit 8 videos (research/frames/<video id>.md),
copied as written on the board, justifications verbatim (tests/fixtures/board_derivations_predicate.json).

"expect" says what the board should give: "complete" for a derivation the lecturer finished correctly,
"rejected" with the lines the checker must reject and why (a board slip: a line with no justification,
a misread-looking glyph that is a slip such as `10 PM` or `ACP`, a letter that reads as another letter
(xIWzzVU4lZ8 line 16: `Hi` for `Hj`), a wrong citation (2uF6WwyuT9g D3 line 10: `4 8 ADJ`); or a genuinely
invalid step). A glyph the lecturer reads aloud and that gives the written result is normalized in the
raw entry, not counted as a slip (`5 EI`, `7 8 ADJ`, `2 BC 3 MP`; the note says so under "unsure"). A board
line is never changed to make it pass: an entry "<id>-corrected" holds the corrected lines, says which line
it corrects and why ("corrections"), and must then be complete.
"""

import json
import os
import unittest

from phl245.logic.derivation import Options, check
from phl245.logic.syntax import parse
from tests.predicate_oracle import countermodel

FIXTURE = os.path.join(os.path.dirname(__file__), "fixtures", "board_derivations_predicate.json")
UNIT6 = ["2uF6WwyuT9g", "L0YtcJTSngk", "Ove-x6_xrMk", "HEdbcNPX4Aw", "joNLORjYtNk", "xIWzzVU4lZ8",
         "OROAXl9ND00", "Z3QRzh-8dnk", "M8M46NecJU8", "oUFrEfh5rOk", "6rmpC2W5Qpo"]
UNIT8 = ["xKN3MNZhlqY", "E1weRMzM08I", "xrUthjZyFcU", "mZjXO07Rk7o", "IPKT1nKipkY", "inN_KiEZZ10",
         "cR6P2O6bFlI"]
# Videos with no finished derivation on screen (research/frames): Ove-x6_xrMk shows show-line
# breakdowns only; xKN3MNZhlqY's slide derivation never closes line 1; cR6P2O6bFlI's problem 8 has no
# closing line on any frame (only its problem 9 is finished).
NO_FINISHED = {"Ove-x6_xrMk", "xKN3MNZhlqY"}


def load():
    with open(FIXTURE, encoding="utf-8") as f:
        return json.load(f)


def run(e):
    return check([parse(p) for p in e["premises"]], parse(e["conclusion"]),
                 [tuple(line) for line in e["lines"]], Options(rules="all"))


class PredicateBoardDerivations(unittest.TestCase):
    def test_fixture_is_well_formed(self):
        entries = load()
        ids = [e["id"] for e in entries]
        self.assertEqual(len(ids), len(set(ids)))
        by_id = {e["id"]: e for e in entries}
        for e in entries:
            self.assertIn(e["expect"], ("complete", "rejected"), e["id"])
            self.assertIn(e["unit"], (6, 8), e["id"])
            self.assertIn(e["video"], UNIT6 if e["unit"] == 6 else UNIT8, e["id"])
            self.assertTrue(e["lines"], e["id"])
            for line in e["lines"]:
                self.assertEqual(len(line), 2, e["id"])
            if e["expect"] == "rejected":
                self.assertTrue(e["rejected_lines"] and e["why"], e["id"])
            if "corrected_from" in e:
                # a corrected entry differs from the board exactly in the lines it lists, each with a reason
                board = by_id[e["corrected_from"]]
                self.assertTrue(e["id"].endswith("-corrected") and "corrected by the app" in e["title"])
                self.assertEqual((board["premises"], board["conclusion"]), (e["premises"], e["conclusion"]))
                self.assertEqual(len(board["lines"]), len(e["lines"]), e["id"])
                changed = {c["line"] for c in e["corrections"]}
                self.assertTrue(changed and all(c["reason"] for c in e["corrections"]), e["id"])
                for c in e["corrections"]:
                    self.assertEqual(board["lines"][c["line"] - 1], c["board"], e["id"])
                    self.assertEqual(e["lines"][c["line"] - 1], c["app"], e["id"])
                for n, (a, b) in enumerate(zip(board["lines"], e["lines"]), 1):
                    if n not in changed:
                        self.assertEqual(a, b, (e["id"], n))
        # every Unit 6 and Unit 8 video with a finished derivation is represented
        videos = {e["video"] for e in entries}
        for v in UNIT6 + UNIT8:
            if v not in NO_FINISHED:
                self.assertIn(v, videos)

    def test_every_board_derivation(self):
        for e in load():
            with self.subTest(e["id"], title=e["title"]):
                rep = run(e)
                bad = [(r.number, r.message) for r in rep.lines if not r.ok]
                if e["expect"] == "complete":
                    self.assertEqual(bad, [])
                    self.assertTrue(rep.complete, rep.message)
                else:
                    self.assertFalse(rep.complete)
                    self.assertEqual([n for n, _ in bad], e["rejected_lines"], (e["why"], bad))
                    # each board slip is rejected for its own reason, not as a knock-on
                    messages = dict(bad)
                    self.assertTrue(e.get("slip_messages"), e["id"])
                    for line, fragment in e["slip_messages"].items():
                        self.assertIn(fragment, messages[int(line)], (e["id"], line))

    def test_masked_slip_order_matters_line_17(self):
        """xIWzzVU4lZ8 line 17 (∃y∃x(Fx∧Hj), j where the conclusion has y) is masked by the slips on lines
        14 and 16. With only those two repaired, line 17 as written is still rejected, for its own reason."""
        e = next(x for x in load() if x["id"] == "xIWzzVU4lZ8-1-corrected")
        lines = [tuple(x) for x in e["lines"]]
        lines[16] = ("∃y∃x(Fx∧Hj)", "16 EG DD")
        rep = run(dict(e, lines=lines))
        self.assertFalse(rep.complete)
        bad = [(r.number, r.message) for r in rep.lines if not r.ok]
        self.assertEqual([n for n, _ in bad], [17], bad)
        self.assertIn("∃y∃x(Fx ∧ Hy)", bad[0][1])

    def test_masked_slip_order_matters_line_16(self):
        """xIWzzVU4lZ8 line 16 appears to read ∃x(Fx∧Hi) (a short stroke, not the hooked j of lines 14, 15 and
        17), while line 15 is Fi∧Hj: an eg that changes an unrelated term. It is masked in the raw entry by
        the missing justification on line 14. With line 14 repaired, line 16 as read is rejected for its own
        reason (line 17 then fails only as a knock-on)."""
        e = next(x for x in load() if x["id"] == "xIWzzVU4lZ8-1-corrected")
        lines = [tuple(x) for x in e["lines"]]
        lines[15] = ("∃x(Fx∧Hi)", "15 EG")
        rep = run(dict(e, lines=lines))
        self.assertFalse(rep.complete)
        bad = [(r.number, r.message) for r in rep.lines if not r.ok]
        self.assertEqual([n for n, _ in bad], [16, 17], bad)
        self.assertIn("∃x(Fx ∧ Hi) does not follow by eg from Fi ∧ Hj", bad[0][1])

    def test_every_rejected_board_has_a_complete_correction_or_reason(self):
        entries = load()
        corrected = {e["corrected_from"] for e in entries if "corrected_from" in e}
        for e in entries:
            if e["expect"] == "rejected":
                self.assertIn(e["id"], corrected, e["id"])

    def test_completed_arguments_have_no_small_countermodel(self):
        """The arguments the boards prove are valid: no model of size 1-3 makes the premises true and
        the conclusion false (a check of the fixture, independent of the checker)."""
        for e in load():
            if e["expect"] != "complete":
                continue
            with self.subTest(e["id"]):
                found = countermodel([parse(p) for p in e["premises"]], parse(e["conclusion"]))
                self.assertIsNone(found, e["id"])


if __name__ == "__main__":
    unittest.main()
