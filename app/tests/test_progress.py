"""The figures of the progress page (phl245/progress.py) against a store with known contents."""

import datetime as dt
import os
import tempfile
import unittest

from phl245 import data, progress
from phl245.store import Store

VIDEOS = [{"id": "v0", "unit": 0}, {"id": "v1", "unit": 1}, {"id": "v2", "unit": 1}, {"id": "v3", "unit": 2}]
UNITS = {
    1: {"cards": [{"id": "c1"}, {"id": "c2"}, {"id": "c3"}],
        "quiz": [{"id": "q1"}, {"id": "q2"}], "drills": []},
    2: {"cards": [], "quiz": [{"id": "q3"}], "drills": [{"id": "d1"}, {"id": "d2"}]},
}
DERIVATIONS = [{"id": "der-1"}, {"id": "der-2"}]
MODELS = [{"id": "mdl-1", "kind": "invalid"}, {"id": "mdl-2", "kind": "expansion"},
          {"id": "mdl-3", "kind": "expansion"}]
DAY = dt.date(2026, 12, 8)


class Progress(unittest.TestCase):
    def setUp(self):
        self.folder = tempfile.TemporaryDirectory()
        self.store = Store(os.path.join(self.folder.name, "s.sqlite"))

    def tearDown(self):
        self.store.close()
        self.folder.cleanup()

    def summary(self, on=DAY):
        return progress.summary(self.store, VIDEOS, UNITS.get, DERIVATIONS, MODELS, on)

    def unit(self, n, on=DAY):
        return next(u for u in self.summary(on)["units"] if u["unit"] == n)

    def test_empty_store(self):
        s = self.summary()
        self.assertEqual(s["videos"], {"watched": 0, "total": 4})
        self.assertEqual(s["cards"], {"seen": 0, "due": 0, "total": 3})
        self.assertEqual([u["unit"] for u in s["units"]], list(range(0, 10)))
        self.assertEqual(self.unit(1)["quiz"], {"right": 0, "tried": 0, "total": 2})
        self.assertIsNone(self.unit(1)["drills"])          # a unit with no drills shows no drill count
        self.assertIsNone(self.unit(2)["cards"])
        self.assertIsNone(self.unit(5)["quiz"])            # no content for the unit
        self.assertEqual(s["derivations"], {"right": 0, "tried": 0, "total": 2})
        self.assertEqual(s["models"], {"right": 0, "tried": 0, "total": 3})
        self.assertTrue(all(t["answers"] == 0 for t in s["trainers"]))
        self.assertEqual(progress.fraction(self.unit(1)), 0.0)
        self.assertEqual(progress.fraction(self.unit(5)), 0.0)

    def test_videos(self):
        self.store.set_watched("v1", True)
        self.store.set_watched("v0", True)
        self.store.set_watched("v3", True)
        self.store.set_watched("v3", False)                # unmarked again
        self.store.set_watched("gone", True)               # not in the index: not counted
        s = self.summary()
        self.assertEqual(s["videos"], {"watched": 2, "total": 4})
        self.assertEqual(self.unit(1)["videos"], {"watched": 1, "total": 2})
        self.assertEqual(self.unit(0)["videos"], {"watched": 1, "total": 1})
        self.assertEqual(self.unit(2)["videos"], {"watched": 0, "total": 1})

    def test_cards_seen_and_due(self):
        self.store.review("c1", "good", DAY)
        self.store.review("c2", "again", DAY)
        due = dt.date.fromisoformat(self.store.card("c1")["due"])
        self.assertGreater(due, DAY)
        cards = self.unit(1, DAY)["cards"]
        self.assertEqual((cards["seen"], cards["total"]), (2, 3))
        expected = sum(1 for c in ("c1", "c2") if self.store.card(c)["due"] <= DAY.isoformat())
        self.assertEqual(cards["due"], expected)
        later = self.unit(1, DAY + dt.timedelta(days=4000))["cards"]
        self.assertEqual(later["due"], 2)                  # every seen card is due by then
        self.assertEqual(self.summary()["cards"]["seen"], 2)

    def test_right_means_right_at_least_once(self):
        self.store.record_attempt("quiz", "q1", 1, False)
        self.store.record_attempt("quiz", "q1", 1, True)
        self.store.record_attempt("quiz", "q1", 1, False)
        self.store.record_attempt("quiz", "q2", 1, False)
        self.store.record_attempt("quiz", "removed-question", 1, True)     # not in the content
        self.store.record_attempt("drill", "q3", 2, True)                  # another kind: not a quiz answer
        self.assertEqual(self.unit(1)["quiz"], {"right": 1, "tried": 2, "total": 2})
        self.assertEqual(self.unit(2)["quiz"], {"right": 0, "tried": 0, "total": 1})
        self.store.record_attempt("drill", "d2", 2, True)
        self.assertEqual(self.unit(2)["drills"], {"right": 1, "tried": 1, "total": 2})

    def test_tools(self):
        self.store.record_attempt("derivation", "der-1", 4, False)
        self.store.record_attempt("derivation", "der-2", 6, True)
        self.store.record_attempt("derivation", "own:P / P", 4, True)      # the user's own argument
        self.store.record_attempt("models", "mdl-1", 9, True)
        self.store.record_attempt("expansion", "mdl-2", 9, True)
        self.store.record_attempt("expansion", "mdl-3", 9, False)
        self.store.record_attempt("models", "own-invalid:x", 9, True)
        for ok in (True, True, False):
            self.store.record_attempt("syntax", "kind", 2, ok)
        self.store.record_attempt("syntax", "main", 2, True)
        self.store.record_attempt("tva", "invalid", 2, False)
        s = self.summary()
        self.assertEqual(s["derivations"], {"right": 1, "tried": 2, "total": 2})
        self.assertEqual(s["models"], {"right": 2, "tried": 3, "total": 3})
        trainers = {t["kind"]: (t["right"], t["answers"]) for t in s["trainers"]}
        self.assertEqual(trainers, {"syntax": (3, 4), "table": (0, 0), "property": (0, 0), "tva": (0, 1)})

    def test_a_models_problem_is_read_from_its_own_kind_of_attempt(self):
        # review gate 3k2: an "expansion" attempt cannot solve a model-building problem, nor the reverse
        self.store.record_attempt("expansion", "mdl-1", 9, True)
        self.store.record_attempt("models", "mdl-2", 9, True)
        self.assertEqual(self.summary()["models"], {"right": 0, "tried": 0, "total": 3})

    def test_a_card_row_without_a_review_is_not_seen(self):
        # a backup may hold a card row that was never reviewed (review gate 3k2)
        self.store.db.execute("INSERT INTO card (id, due, interval, ease, reps, lapses, last) "
                              "VALUES ('c1', ?, 0, 2.5, 0, 0, NULL)", (DAY.isoformat(),))
        self.store.db.commit()
        self.assertEqual(self.unit(1)["cards"], {"seen": 0, "due": 1, "total": 3})
        self.store.review("c2", "again", DAY)              # a first review graded "again" is a review
        self.assertEqual(self.unit(1)["cards"]["seen"], 1)

    def test_lines_and_bar(self):
        self.store.set_watched("v1", True)
        self.store.review("c1", "good", DAY)
        self.store.record_attempt("quiz", "q1", 1, True)
        row = self.unit(1)
        self.assertEqual(progress.unit_line(row),
                         f"Videos 1 of 2 · Cards 1 of 3 seen, {row['cards']['due']} due · Quiz 1 of 2 right")
        self.assertAlmostEqual(progress.fraction(row), (1 / 2 + 1 / 3 + 1 / 2) / 3)
        self.assertEqual(progress.unit_line(self.unit(5)), "Nothing to track")
        self.assertEqual(progress.unit_line(self.unit(0)), "Videos 0 of 1")

    def test_attempt_items(self):
        self.store.record_attempt("quiz", "q1", 1, True)
        self.store.record_attempt("quiz", "q1", 1, False)
        self.store.record_attempt("drill", "q1", 1, False)
        self.assertEqual(self.store.attempt_items(), {("quiz", "q1"): (1, 2), ("drill", "q1"): (0, 1)})


class RealContent(unittest.TestCase):
    """The shipped content gives every unit a row with videos, cards and a quiz."""

    def test_shipped_content(self):
        import json
        from importlib import resources
        from phl245.logic import modeltask
        folder = tempfile.TemporaryDirectory()
        store = Store(os.path.join(folder.name, "s.sqlite"))
        try:
            derivations = json.loads(resources.files("phl245.content").joinpath("derivations.json")
                                     .read_text(encoding="utf-8"))["problems"]
            videos = data.load_videos()
            s = progress.summary(store, videos, data.load_unit, derivations, modeltask.load_problems())
            self.assertEqual(s["videos"]["total"], len(videos))
            self.assertEqual(s["derivations"]["total"], len(derivations))
            self.assertEqual(len({p["id"] for p in derivations}), len(derivations))
            # the pages save at most ID_LIMIT characters of an id: every id must fit, or two could share one
            for p in derivations + modeltask.load_problems():
                self.assertLessEqual(len(p["id"]), progress.ID_LIMIT, p["id"])
            for n in progress.UNITS:
                row = next(u for u in s["units"] if u["unit"] == n)
                self.assertTrue(row["cards"] and row["quiz"] and row["videos"]["total"], n)
            self.assertEqual(s["cards"]["total"],
                             sum(len(data.load_unit(n)["cards"]) for n in progress.UNITS))
        finally:
            store.close()
            folder.cleanup()


if __name__ == "__main__":
    unittest.main()
