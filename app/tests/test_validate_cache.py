"""The validator's cache of model searches (tools/validate_content.py: SearchCache, Searches, main).

The cache holds only "no difference found" results, keyed by a hash of everything the search depends on.
Here everything runs on a small content folder made on the spot, with its own cache file, so none of it
touches the real content or the real cache."""
import ast
import contextlib
import hashlib
import inspect
import io
import json
import os
import stat
import tempfile
import textwrap
import unittest
from unittest import mock

from phl245.logic import models
from phl245.logic.practice import parse_scheme
from phl245.logic.syntax import parse
from tools import validate_content as vc

SCHEME = {"F1": "{1} is a frog", "G1": "{1} is green", "L2": "{1} loves {2}", "a": "Alice"}
ANSWER = "∀x(Fx → Gx) ∧ ∃yL(ya)"
GOOD = "∼∃x(Fx ∧ ∼Gx) ∧ ∃yL(ya)"
BAD = "∀x(Fx ∧ Gx) ∧ ∃yL(ya)"
BAD2 = "∀x(Fx → Gx) ∧ ∀yL(ya)"


def drill(*alternatives, answer=ANSWER, did="u9-d1"):
    return {"id": did, "english": "e", "scheme": SCHEME, "answer": answer, "explain": "e",
            "source": "app", "certainty": "clear", "cite": [], "alternatives": list(alternatives)}


class Fixture(unittest.TestCase):
    """A content folder with videos.json and unit9.json, and a cache path beside it."""

    def setUp(self):
        vc.errors.clear()
        self.addCleanup(vc.errors.clear)
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.content = os.path.join(self.tmp.name, "content")
        os.mkdir(self.content)
        with open(os.path.join(self.content, "videos.json"), "w", encoding="utf-8") as fh:
            json.dump([], fh)
        self.cache = os.path.join(self.tmp.name, "cache.json")
        self.reviewed = os.path.join(self.tmp.name, "reviewed.json")
        for target, value in (("CONTENT", self.content), ("CACHE_PATH", self.cache),
                              ("REVIEWED_PATH", self.reviewed)):
            patcher = mock.patch.object(vc, target, value)
            patcher.start()
            self.addCleanup(patcher.stop)
        # the alternatives that are equivalent to ANSWER, as a reviewer would have marked them after
        # proving them (an alternative on a drill that is not monadic must be in the reviewed list)
        good = drill(GOOD, "∀x(∼Gx → ∼Fx) ∧ ∼∀y∼L(ya)", "∀x(∼Gx → ∼Fx) ∧ ∃yL(ya)")
        with open(self.reviewed, "w", encoding="utf-8") as fh:
            json.dump({"format": 1, "reviewed": dict(vc.drill_alternatives_to_review(good))}, fh)

    def write_unit(self, *drills):
        with open(os.path.join(self.content, "unit9.json"), "w", encoding="utf-8") as fh:
            json.dump({"unit": 9, "title": "t", "sections": [], "cards": [], "quiz": [],
                       "drills": list(drills)}, fh)

    def main(self, *args):
        vc.errors.clear()
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            status = vc.main(list(args))
        return status, out.getvalue().strip().splitlines()

    def stored(self):
        with open(self.cache, encoding="utf-8") as fh:
            return json.load(fh)["no_difference"]


class CacheKey(unittest.TestCase):
    def key(self, f=GOOD, answer=ANSWER, scheme=SCHEME):
        return vc.search_key(parse(f), parse(answer), parse_scheme(scheme))

    def test_the_key_is_stable_and_whitespace_blind(self):
        self.assertEqual(self.key(), self.key())
        self.assertEqual(self.key(), self.key(f="∼∃x(Fx∧∼Gx)  ∧  ∃yL(ya)"))
        self.assertRegex(self.key(), r"^[0-9a-f]{64}$")

    def test_the_key_changes_with_everything_the_search_depends_on(self):
        base = self.key()
        self.assertNotEqual(base, self.key(f=BAD))
        self.assertNotEqual(base, self.key(answer=BAD))
        self.assertNotEqual(base, self.key(scheme={**SCHEME, "H1": "{1} hops"}))
        self.assertNotEqual(base, self.key(scheme={"F1": "{1} is a frog", "G1": "{1} is green", "L3": "{1}{2}{3}",
                                                   "a": "Alice"}))
        for name, value in [("SEARCH_VERSION", 2), ("HARD_SIZE", 4), ("HARD_BUDGET", 1 << 20),
                            ("HARD_WORK", 1 << 20), ("HARD_SEEDS", (1, 2))]:
            with mock.patch.object(vc, name, value):
                self.assertNotEqual(base, self.key(), name)
        with mock.patch.object(models, "MAX_MASK_BITS", 1 << 20):
            self.assertNotEqual(base, self.key())

    def test_the_text_of_the_scheme_is_not_part_of_the_key(self):
        self.assertEqual(self.key(), self.key(scheme={**SCHEME, "a": "Alicia"}))


class CacheFile(Fixture):
    def test_missing_corrupt_and_odd_files_are_an_empty_cache(self):
        self.assertEqual(vc.SearchCache(self.cache).entries, {})
        for text in ["", "{", "[]", "null", '{"format": 1}', '{"format": 2, "no_difference": {}}',
                     '{"format": 1, "no_difference": {"a": 1}}', '{"format": 1, "no_difference": []}']:
            with open(self.cache, "w", encoding="utf-8") as fh:
                fh.write(text)
            c = vc.SearchCache(self.cache)
            self.assertEqual(c.entries, {}, text)
            self.assertIsNotNone(c.problem, text)
        with open(self.cache, "wb") as fh:
            fh.write(b"\xff\xfe\x00")
        self.assertEqual(vc.SearchCache(self.cache).entries, {})

    def test_save_is_atomic_and_leaves_no_temporary_file(self):
        c = vc.SearchCache(self.cache)
        c.add("k" * 64, "label")
        c.save(prune=False)
        self.assertEqual(os.listdir(self.tmp.name).count("cache.json"), 1)
        self.assertEqual([n for n in os.listdir(self.tmp.name) if n.endswith(".tmp")], [])
        self.assertEqual(vc.SearchCache(self.cache).entries, {"k" * 64: "label"})
        with mock.patch("os.replace", side_effect=OSError("boom")):           # a failed replace
            c.add("j" * 64, "again")
            c.save(prune=False)
        self.assertIn("not saved", c.problem)
        self.assertEqual([n for n in os.listdir(self.tmp.name) if n.endswith(".tmp")], [])
        self.assertEqual(vc.SearchCache(self.cache).entries, {"k" * 64: "label"})   # the old file stands

    def test_a_read_only_folder_is_not_an_error(self):
        folder = os.path.join(self.tmp.name, "ro")
        os.mkdir(folder)
        c = vc.SearchCache(os.path.join(folder, "cache.json"))
        c.add("k" * 64, "label")
        os.chmod(folder, stat.S_IRUSR | stat.S_IXUSR)
        self.addCleanup(os.chmod, folder, stat.S_IRWXU)
        c.save(prune=False)                                   # does not raise (root can write anyway)
        self.assertTrue(c.problem is None or "not saved" in c.problem)

    def test_no_path_means_no_cache(self):
        c = vc.SearchCache(None)
        c.add("k", "x")
        self.assertFalse(c.has("k"))
        c.save(prune=True)


class RunsAgainstTheCache(Fixture):
    def test_first_run_searches_second_run_reads_the_cache(self):
        self.write_unit(drill(GOOD, "∀x(∼Gx → ∼Fx) ∧ ∼∀y∼L(ya)"))
        status, lines = self.main("--workers", "1")
        self.assertEqual(status, 0, lines)
        self.assertEqual(lines[-1], "content ok (1 unit files); model searches: 2 run, 0 taken from cache")
        self.assertEqual(len(self.stored()), 2)
        status, lines = self.main("--workers", "1")
        self.assertEqual(status, 0)
        self.assertEqual(lines[-1], "content ok (1 unit files); model searches: 0 run, 2 taken from cache")

    def test_a_cached_result_is_used_and_not_searched_again(self):
        self.write_unit(drill(GOOD))
        self.main("--workers", "1")
        with mock.patch.object(vc, "hard_difference", side_effect=AssertionError("searched")):
            status, lines = self.main("--workers", "1")
        self.assertEqual(status, 0, lines)

    def test_a_difference_is_never_cached_and_always_reported(self):
        self.write_unit(drill(GOOD, BAD, BAD2))
        for expected in ("3 run, 0 taken from cache", "2 run, 1 taken from cache"):
            status, lines = self.main("--workers", "1")
            self.assertEqual(status, 1)
            self.assertEqual(sum("is not equivalent to the answer" in e for e in vc.errors), 2, vc.errors)
            self.assertTrue(any(BAD in e for e in vc.errors) and any(BAD2 in e for e in vc.errors))
            self.assertEqual(lines[-1], "model searches: " + expected)
            self.assertEqual(len(self.stored()), 1)            # only the alternative with no difference

    def test_no_cache_runs_everything_and_leaves_the_file_alone(self):
        self.write_unit(drill(GOOD))
        self.main("--workers", "1")
        before = os.stat(self.cache).st_mtime_ns, self.stored()
        status, lines = self.main("--no-cache", "--workers", "1")
        self.assertEqual(status, 0)
        self.assertEqual(lines[-1], "content ok (1 unit files); model searches: 1 run, 0 taken from cache "
                                    "(cache off)")
        self.assertEqual((os.stat(self.cache).st_mtime_ns, self.stored()), before)
        os.unlink(self.cache)
        self.main("--no-cache", "--workers", "1")
        self.assertFalse(os.path.exists(self.cache))

    def test_a_corrupt_or_unwritable_cache_just_means_searching(self):
        self.write_unit(drill(GOOD))
        with open(self.cache, "w", encoding="utf-8") as fh:
            fh.write("{not json")
        status, lines = self.main("--workers", "1")
        self.assertEqual(status, 0)
        self.assertTrue(any(line.startswith("note: cache") and "ignored" in line for line in lines), lines)
        self.assertEqual(lines[-1], "content ok (1 unit files); model searches: 1 run, 0 taken from cache")
        self.assertEqual(len(self.stored()), 1)              # and the file was replaced by a good one
        with mock.patch("tempfile.mkstemp", side_effect=PermissionError("read-only")):
            os.unlink(self.cache)
            status, lines = self.main("--workers", "1")
        self.assertEqual(status, 0)
        self.assertTrue(any("not saved" in line for line in lines), lines)

    def test_a_changed_alternative_or_version_is_searched_again(self):
        self.write_unit(drill(GOOD))
        self.main("--workers", "1")
        self.write_unit(drill(GOOD, "∀x(∼Gx → ∼Fx) ∧ ∃yL(ya)"))
        self.assertEqual(self.main("--workers", "1")[1][-1],
                         "content ok (1 unit files); model searches: 1 run, 1 taken from cache")
        with mock.patch.object(vc, "SEARCH_VERSION", vc.SEARCH_VERSION + 1):
            self.assertEqual(self.main("--workers", "1")[1][-1],
                             "content ok (1 unit files); model searches: 2 run, 0 taken from cache")

    def test_entries_no_longer_used_are_dropped_after_a_full_run(self):
        self.write_unit(drill(GOOD, "∀x(∼Gx → ∼Fx) ∧ ∃yL(ya)"))
        self.main("--workers", "1")
        self.write_unit(drill(GOOD))
        self.main("--workers", "1")
        self.assertEqual(len(self.stored()), 1)

    def test_the_pool_gives_the_same_answers_as_one_process(self):
        self.write_unit(drill(GOOD, BAD, "∀x(∼Gx → ∼Fx) ∧ ∃yL(ya)", BAD2),
                        drill(BAD2, "∀x(∼Gx → ∼Fx) ∧ ∃yL(ya)", did="u9-d2"))
        status1, lines1 = self.main("--no-cache", "--workers", "1")
        errors1 = list(vc.errors)
        status2, lines2 = self.main("--no-cache", "--workers", "2")
        self.assertEqual((status1, errors1, lines1), (status2, list(vc.errors), lines2))
        self.assertEqual(len(errors1), 3)
        self.assertEqual(lines1[-1], "model searches: 4 run, 0 taken from cache (cache off)")

    def test_check_unit_alone_searches_at_once(self):
        # the tests of the other validator checks call check_unit directly: no cache, no batching
        self.write_unit(drill(BAD))
        vc.errors.clear()
        vc.check_unit(os.path.join(self.content, "unit9.json"), set(), None)
        self.assertEqual(len(vc.errors), 1)
        self.assertIn("is not equivalent to the answer", vc.errors[0])
        self.assertFalse(os.path.exists(self.cache))


class SearchCodeFingerprint(unittest.TestCase):
    """The code of the search is part of every cache key through vc.search_fingerprint(), worked out
    from the code itself (review gate 3h, finding 2): no version number has to be bumped by hand.
    (SEARCH_VERSION is still in the key, for a change the code cannot show.) This used to pin a hash
    of a hand-made list of parts against SEARCH_VERSION; the list is now found from the code, and these
    tests check that it holds every part of the search and that a change to any part changes the key."""

    PARTS = ["find_difference", "_Batch", "_EveryModel", "_RandomModels", "_random_members",
             "_digit_window", "_repeat", "_choices", "_choice_counts", "_cost", "_op_depth",
             "evaluate", "_Evaluator", "check_ast", "signature"]

    def key(self):
        return vc.search_key(parse(GOOD), parse(ANSWER), parse_scheme(SCHEME))

    def test_every_part_of_the_search_is_fingerprinted(self):
        parts, constants = vc.search_parts()
        names = {p.__qualname__ for p in parts if p.__module__ == models.__name__}
        self.assertLessEqual(set(self.PARTS), names)
        self.assertIn(vc.hard_difference, parts)
        for name in ("CHUNK_BITS", "MAX_CHOICES", "MAX_MASK_BITS", "_OVERHEAD", "RECHECK_WORK"):
            self.assertIn(f"{models.__name__}.{name}", constants)
        for name in ("HARD_SIZE", "HARD_BUDGET", "HARD_WORK", "HARD_SEEDS"):
            self.assertIn(f"validate_content.{name}", constants)

    def test_a_change_to_any_part_changes_the_key(self):
        base = self.key()
        real = vc._code_of
        for target in self.PARTS + ["hard_difference"]:
            def changed(obj, target=target):
                return real(obj) + ("#" if obj.__qualname__ == target else "")
            vc.search_fingerprint.cache_clear()
            try:
                with mock.patch.object(vc, "_code_of", changed):
                    self.assertNotEqual(base, self.key(), target)
            finally:
                vc.search_fingerprint.cache_clear()
        self.assertEqual(base, self.key())

    def test_the_fingerprint_ignores_docstrings(self):
        def f():
            """a docstring"""
            return 1

        def g():
            return 1
        self.assertEqual(vc._code_of(f).replace("'f'", "'g'"), vc._code_of(g))

    def test_the_effective_chunk_size_is_in_the_key(self):
        base = self.key()
        with mock.patch.object(models, "CHUNK_BITS", 64):
            self.assertNotEqual(base, self.key())


if __name__ == "__main__":
    unittest.main()
