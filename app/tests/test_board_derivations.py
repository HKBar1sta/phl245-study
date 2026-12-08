import json
import os
import unittest

from phl245.logic.derivation import Options, check
from phl245.logic.syntax import parse

FIXTURE = os.path.join(os.path.dirname(__file__), "fixtures", "board_derivations.json")


# Every derivation that is finished on screen in the Unit 4 lecture videos, copied from the
# transcriptions in research/frames/<video id>.md (see tests/fixtures/board_derivations.json).
# "expect" says what the BOARD shows should be the case (a derivation the lecturer finished
# correctly is "complete"), not what the checker happens to return.
class BoardDerivations(unittest.TestCase):
    def test_fixture_is_well_formed(self):
        with open(FIXTURE, encoding="utf-8") as f:
            entries = json.load(f)
        self.assertGreater(len(entries), 0)
        ids = [e["id"] for e in entries]
        self.assertEqual(len(ids), len(set(ids)))
        for e in entries:
            self.assertIn(e["expect"], ("complete", "rejected"), e["id"])
            self.assertTrue(e["lines"], e["id"])
            for line in e["lines"]:
                self.assertEqual(len(line), 2, e["id"])

    def test_every_board_derivation(self):
        with open(FIXTURE, encoding="utf-8") as f:
            entries = json.load(f)
        for e in entries:
            with self.subTest(e["id"], title=e["title"]):
                rep = check([parse(p) for p in e["premises"]], parse(e["conclusion"]),
                            [tuple(line) for line in e["lines"]], Options(rules="all"))
                bad = [(r.number, r.message) for r in rep.lines if not r.ok]
                if e["expect"] == "complete":
                    self.assertEqual(bad, [])
                    self.assertTrue(rep.complete, rep.message)
                else:
                    self.assertFalse(rep.complete)
                    bad_numbers = [n for n, _ in bad]
                    wanted = e["rejected_lines"]
                    self.assertTrue(wanted, "a rejected entry must name its rejected lines")
                    # exactly the named lines, or the first named line (later ones only as a knock-on)
                    self.assertTrue(
                        bad_numbers == wanted or (bad_numbers[:1] == wanted[:1] and set(wanted) <= set(bad_numbers)),
                        "expected rejected lines %s (%s), checker rejected %s" % (wanted, e["why"], bad))


if __name__ == "__main__":
    unittest.main()
