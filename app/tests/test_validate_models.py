"""The content validator's checks of models.json (tools/validate_content.py, check_models)."""
import json
import os
import tempfile
import unittest

from tools import validate_content as vc

VIDEOS = {"abf35OSir08"}
TINDEX = {"abf35OSir08": {"15:14"}}


def lecture(**kw):
    p = {"id": "mdl-x", "group": "From the lectures, Unit 9", "kind": "invalid", "premises": ["Fa"],
         "conclusion": "Ga", "ud": 2, "source": "lecture", "title": "t",
         "cite": [{"v": "abf35OSir08", "t": "15:14"}]}
    p.update(kw)
    return {k: v for k, v in p.items() if v is not None}


def app(**kw):
    p = {"id": "mdl-p", "group": "Practice", "kind": "consistent", "sentences": ["∃xFx"], "ud": 1,
         "source": "app", "level": 1}
    p.update(kw)
    return {k: v for k, v in p.items() if v is not None}


class ModelsFile(unittest.TestCase):
    def problems(self, *items, raw=None):
        vc.errors.clear()
        self.addCleanup(vc.errors.clear)
        with tempfile.TemporaryDirectory() as folder:
            path = os.path.join(folder, "models.json")
            with open(path, "w", encoding="utf-8") as fh:
                json.dump(raw if raw is not None else {"note": "n", "problems": list(items)}, fh)
            vc.check_models(path, VIDEOS, TINDEX)
        return list(vc.errors)

    def one(self, item, words):
        errors = self.problems(item)
        self.assertEqual(len(errors), 1, errors)
        self.assertIn(words, errors[0])

    def test_good_items_pass(self):
        self.assertEqual(self.problems(lecture(), app(),
                                       app(id="mdl-e", kind="expansion", sentences=["∀x∃yL(xy)"], ud=2)), [])

    def test_the_real_file_passes(self):
        vc.errors.clear()
        self.addCleanup(vc.errors.clear)
        with open(os.path.join(vc.CONTENT, "videos.json"), encoding="utf-8") as fh:
            videos = {v["id"] for v in json.load(fh)}
        problems = vc.check_models(os.path.join(vc.CONTENT, "models.json"), videos, vc.load_transcript_index())
        self.assertEqual(vc.errors, [])
        self.assertGreater(len(problems), 30)

    def test_shape(self):
        self.assertTrue(self.problems(raw=[]))
        self.assertTrue(self.problems(raw={"problems": []}))
        self.one(lecture(kind="valid"), "kind must be one of")
        self.one(lecture(id="x-1"), "starting with 'mdl-'")
        self.assertIn("duplicate id", " ".join(self.problems(lecture(), lecture())))
        self.one(lecture(extra=1), "unknown fields")
        self.one(lecture(sentences=["Fa"]), "not 'sentences'")
        self.one(app(premises=["Fa"]), "not premises and a conclusion")
        self.one(app(sentences=[]), "non-empty list")
        self.one(lecture(ud=9), "'ud' must be a whole number from 1 to 4")
        self.one(app(kind="expansion", sentences=["∀xFx"], ud=4), "from 1 to 3")
        self.one(app(kind="expansion", sentences=["∀xFx"], ud=None), "needs 'ud'")
        self.one(app(ud=None), "needs 'ud'")
        self.one({**app(), "ud": None}, "needs 'ud'")              # an explicit null (gate 3j, finding 5)

    def test_sentences(self):
        self.one(lecture(conclusion="F0"), "does not parse")
        self.one(lecture(conclusion="L(ax)"), "free")
        self.one(lecture(premises=["Fa", "L(ab)", "Fab"]), "does not parse")
        self.one(lecture(premises=["Fa", "L(aa)"], conclusion="La"), "used with")
        self.one(lecture(conclusion="Fa(b)"), "operation")
        self.one(app(kind="expansion", sentences=["∀x∀y(L(xy) ∨ M(yx))"], ud=3), "atomic parts")

    def test_sources_and_citations(self):
        self.one(lecture(cite=[]), "needs a 'cite' list")
        self.one(lecture(cite=[{"v": "nope", "t": "15:14"}]), "unknown video")
        self.one(lecture(cite=[{"v": "abf35OSir08", "t": "15:15"}]), "no transcript paragraph")
        self.one(lecture(title=""), "'title' must be non-empty")
        self.one(lecture(level=2), "only for app problems")
        self.one(app(level=None), "needs 'level'")
        self.one(app(source="book"), "source must be")


if __name__ == "__main__":
    unittest.main()
