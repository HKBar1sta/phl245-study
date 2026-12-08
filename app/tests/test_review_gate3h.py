"""Reproductions of the findings of review gate 3h (reviews/gate3h_models_tool.report.md), one class per
finding. Each test failed before its fix. The governing property: the app never tells a student something
false; "unverified" or an indeterminate answer is the safe fallback."""
import contextlib
import io
import itertools
import json
import os
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

from phl245.logic import models
from phl245.logic.models import Model, signature
from phl245.logic.modeltask import Task, check_model, find_model, own_task
from phl245.logic.modeltext import MAX_MODEL_TEXT, MAX_UD, ModelTextError, format_model, parse_model_text
from phl245.logic.practice import parse_problem, parse_scheme
from phl245.logic.syntax import parse
from phl245.logic.tfe import grade_expansion
from tests.test_validate_content import unit_file
from tests.test_validate_predicate import pdrill
from tools import validate_content as vc

APP = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# a≠a ∨ "there are at least six things": differs from a≠a only in models of six or more members
SIX = "a≠a ∨ ∃u∃v∃w∃x∃y∃z(" + " ∧ ".join(f"{p}≠{q}" for p, q in itertools.combinations("uvwxyz", 2)) + ")"


@contextlib.contextmanager
def reviewed_file(entries=None):
    """vc.REVIEWED_PATH pointed at a temporary list holding `entries` (sha256 -> label)."""
    with tempfile.TemporaryDirectory() as folder:
        path = os.path.join(folder, "reviewed.json")
        if entries is not None:
            with open(path, "w", encoding="utf-8") as fh:
                json.dump({"format": 1, "reviewed": entries}, fh)
        with mock.patch.object(vc, "REVIEWED_PATH", path, create=True):
            yield path


def check_drills(*drills):
    vc.errors.clear()
    with tempfile.TemporaryDirectory() as folder:
        vc.check_unit(unit_file(folder, drills=drills), set(), None)
    out = list(vc.errors)
    vc.errors.clear()
    return out


# ------------------------------------------------------------------ finding 1

class F1ListedAlternativesNeedAReview(unittest.TestCase):
    def test_an_unreviewed_alternative_on_a_non_monadic_drill_fails_validation(self):
        drill = pdrill("a≠a", {"a": "Alice"}, alternatives=[SIX])
        with reviewed_file({}):
            errors = check_drills(drill)
        self.assertTrue(any("needs an independent proof" in e and "--mark-reviewed u9-d1" in e
                            for e in errors), errors)

    def test_a_reviewed_alternative_passes(self):
        good = "∼∃x(Fx ∧ ∼Gx) ∧ ∃yL(ya)"
        drill = pdrill(alternatives=[good])
        with reviewed_file({}):
            self.assertTrue(check_drills(drill))
        key = vc.review_key(parse(good), parse(drill["answer"]), parse_scheme(drill["scheme"]))
        with reviewed_file({key: "u9-d1"}):
            self.assertEqual(check_drills(drill), [])

    def test_the_review_key_depends_on_answer_alternative_and_letters(self):
        s = parse_scheme(pdrill()["scheme"])
        base = vc.review_key(parse("∃yL(ya)"), parse("∃xL(xa)"), s)
        self.assertNotEqual(base, vc.review_key(parse("∃yL(ay)"), parse("∃xL(xa)"), s))
        self.assertNotEqual(base, vc.review_key(parse("∃yL(ya)"), parse("∃xL(ax)"), s))
        self.assertNotEqual(base, vc.review_key(parse("∃yL(ya)"), parse("∃xL(xa)"),
                                                parse_scheme({**pdrill()["scheme"], "H1": "{1} hops"})))
        self.assertEqual(base, vc.review_key(parse("∃y L(ya)"), parse("∃x L(xa)"),
                                             parse_scheme({**pdrill()["scheme"], "a": "Ann"})))

    def test_monadic_drills_need_no_review(self):
        scheme = {"F1": "{1} is a frog", "G1": "{1} is green"}
        with reviewed_file({}):
            self.assertEqual(check_drills(pdrill("∀x(Fx → Gx)", scheme, alternatives=["∼∃x(Fx ∧ ∼Gx)"])), [])


from tests.test_validate_cache import ANSWER, Fixture, drill as cache_drill  # noqa: E402


class F1MarkReviewed(Fixture):
    """--mark-reviewed and --mark-reviewed-all on a content folder made on the spot."""
    NEW = "∃yL(ya) ∧ ∀x(Fx → Gx)"            # equivalent to ANSWER, not in the fixture's reviewed list

    def reviewed_keys(self):
        with open(self.reviewed, encoding="utf-8") as fh:
            return set(json.load(fh)["reviewed"])

    def test_mark_one_drill_then_it_passes(self):
        self.write_unit(cache_drill(self.NEW))
        status, lines = self.main("--workers", "1")
        self.assertEqual(status, 1)
        self.assertTrue(any("has not been reviewed" in e and "--mark-reviewed u9-d1" in e for e in vc.errors))
        before = self.reviewed_keys()
        status, lines = self.main("--workers", "1", "--mark-reviewed", "u9-d1")
        self.assertEqual(status, 0, lines)
        self.assertTrue(any(line.startswith("marked as reviewed: 1 new") for line in lines), lines)
        self.assertEqual(len(self.reviewed_keys() - before), 1)
        self.assertEqual(self.main("--workers", "1")[0], 0)

    def test_an_unknown_drill_marks_nothing(self):
        self.write_unit(cache_drill(self.NEW))
        before = self.reviewed_keys()
        status, lines = self.main("--workers", "1", "--mark-reviewed", "u9-nope")
        self.assertEqual(status, 2)
        self.assertIn("no predicate drill with the id u9-nope", lines[-1])
        self.assertEqual(self.reviewed_keys(), before)

    def test_mark_all_and_monadic_drills_are_left_out(self):
        mono = {**cache_drill(answer="∀x(Fx → Gx)"), "id": "u9-d2", "scheme": {"F1": "f {1}", "G1": "g {1}"},
                "alternatives": ["∼∃x(Fx ∧ ∼Gx)"]}
        self.write_unit(cache_drill(self.NEW), mono)
        before = self.reviewed_keys()
        status, lines = self.main("--workers", "1", "--mark-reviewed-all")
        self.assertEqual(status, 0, lines)
        self.assertEqual(len(self.reviewed_keys() - before), 1)            # only the non-monadic one

    def test_a_corrupt_list_is_an_error(self):
        self.write_unit(cache_drill(self.NEW))
        with open(self.reviewed, "w", encoding="utf-8") as fh:
            fh.write("{not json")
        status, _ = self.main("--workers", "1")
        self.assertEqual(status, 1)
        self.assertTrue(any(e.startswith("reviewed list:") for e in vc.errors), vc.errors)


# ------------------------------------------------------------------ finding 2

class F2CacheKeyFollowsTheSearchCode(unittest.TestCase):
    def key(self):
        return vc.search_key(parse("∃yL(ya)"), parse("∃xL(xa)"), parse_scheme(pdrill()["scheme"]))

    def test_the_chunk_size_is_in_the_key(self):
        base = self.key()
        with mock.patch.object(models, "CHUNK_BITS", 64):
            self.assertNotEqual(base, self.key())

    def test_a_change_to_the_search_code_changes_the_key(self):
        base = self.key()
        real = vc._code_of

        def changed(obj):
            text = real(obj)
            return text + "changed" if getattr(obj, "__name__", "") == "_digit_window" else text
        vc.search_fingerprint.cache_clear()
        try:
            with mock.patch.object(vc, "_code_of", changed):
                self.assertNotEqual(base, self.key())
        finally:
            vc.search_fingerprint.cache_clear()
        self.assertEqual(base, self.key())


# ------------------------------------------------------------------ finding 3

class F3ExpansionGradingUsesRealModelsOnly(unittest.TestCase):
    def test_a_name_denotes_a_member(self):
        g = grade_expansion(parse("∼Fa ∧ ∀xFx"), 2, "0=1")
        self.assertEqual(g.verdict, "correct", g)

    def test_identity_with_a_name_follows_its_denotation(self):
        g = grade_expansion(parse("∀xx=a"), 1, "0=0")
        self.assertEqual(g.verdict, "correct", g)

    def test_against_every_model(self):
        """compare() says 'equivalent' exactly when the two agree in every model of the size (an
        independent enumeration of models, tests/test_models.py), and a difference it reports is real."""
        import random
        from phl245.logic.syntax import AND, IFF, IMP, OR, Bin, Eq, Name, Not, Pred
        from phl245.logic.tfe import compare
        from tests.test_models import every_model, truth
        rng = random.Random(3)
        for size in (1, 2):
            terms = [Name(str(d)) for d in range(size)] + [Name("a"), Name("b")]

            def atom():
                kind = rng.randrange(3)
                if kind == 0:
                    return Pred("F", (rng.choice(terms),))
                if kind == 1:
                    return Pred("L", (rng.choice(terms), rng.choice(terms)))
                return Eq(rng.choice(terms), rng.choice(terms))

            def formula(depth):
                if depth == 0 or rng.random() < 0.3:
                    return atom()
                if rng.random() < 0.2:
                    return Not(formula(depth - 1))
                return Bin(rng.choice((AND, OR, IMP, IFF)), formula(depth - 1), formula(depth - 1))
            models_ = list(every_model(size, [], [("F", 1), ("L", 2)], ["a", "b"]))
            for m in models_:
                m["names"].update({str(d): d for d in range(size)})
            def put(f, old, new):                  # f with the name `old` replaced by the term `new`
                if isinstance(f, Pred):
                    return Pred(f.name, tuple(new if t == old else t for t in f.args))
                if isinstance(f, Eq):
                    return Eq(new if f.left == old else f.left, new if f.right == old else f.right)
                if isinstance(f, Not):
                    return Not(put(f.sub, old, new))
                return Bin(f.op, put(f.left, old, new), put(f.right, old, new))
            counts = {"equivalent": 0, "different": 0}
            for n in range(300):
                x, y = formula(3), formula(3)
                if n % 2:      # given a=0, x and x with 0 for a agree: needs the denotations to see it
                    pin = Eq(Name("a"), Name("0"))
                    x, y = Bin(AND, pin, x), Bin(AND, pin, put(x, Name("a"), Name("0")))
                same = all(truth(x, m) == truth(y, m) for m in models_)
                verdict, info = compare(x, y, size=size)
                self.assertEqual(verdict, "equivalent" if same else "different", (size, x, y))
                counts[verdict] += 1
                if verdict == "different":
                    den, row, vx, vy = info
                    m = next(m for m in models_ if all(m["names"][k] == v for k, v in den.items())
                             and truth(x, m) == vx and truth(y, m) == vy)
                    self.assertIsNotNone(m)
            self.assertGreater(min(counts.values()), 50, counts)

    def test_a_real_difference_names_the_denotation(self):
        g = grade_expansion(parse("Fa ∧ ∀xFx"), 2, "F0")
        self.assertEqual(g.verdict, "wrong", g)
        self.assertIn("a denotes", g.message)


# ------------------------------------------------------------------ finding 4

HOSTILE = "∀i∀j∀k∀l∀m∀n∀o∀p∀q∀r∀s(F(ijklmnopqrs)↔F(ijklmnopqrs))"


class F4CheckingIsBounded(unittest.TestCase):
    def test_the_hostile_check_ends_quickly_and_says_so(self):
        from phl245.logic.modeltask import CheckTooLarge
        task = own_task("consistent", HOSTILE)
        model = parse_model_text("UD: {0,1,2,3}\nF: {}", signature(list(task.sentences)))
        start = time.perf_counter()
        with self.assertRaises(CheckTooLarge) as cm:
            check_model(task, model)
        self.assertLess(time.perf_counter() - start, 2.0)
        self.assertIn("could not finish", str(cm.exception))

    def test_time_and_memory_of_one_check_in_a_fresh_process(self):
        code = (
            "import resource, time\n"
            "from phl245.logic.models import signature\n"
            "from phl245.logic.modeltask import own_task, check_model, find_model, CheckTooLarge\n"
            "from phl245.logic.modeltext import parse_model_text\n"
            f"task = own_task('consistent', {HOSTILE!r})\n"
            "m = parse_model_text('UD: {0,1,2,3}\\nF: {}', signature(list(task.sentences)))\n"
            "t = time.perf_counter()\n"
            "try:\n    check_model(task, m)\nexcept CheckTooLarge:\n    pass\n"
            "find_model(task)\n"
            "print(time.perf_counter() - t, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)\n")
        out = subprocess.run([sys.executable, "-c", code], cwd=APP, capture_output=True, text=True,
                             timeout=60)
        self.assertEqual(out.returncode, 0, out.stderr)
        took, kib = out.stdout.split()
        self.assertLess(float(took), 2.0)
        self.assertLess(int(kib), 200 * 1024)


# ------------------------------------------------------------------ finding 5

class F5OnlyAsciiNumerals(unittest.TestCase):
    SIG = signature(parse("∀x(Fx → ∃yL(xy)) ∧ Fa"))

    def test_unicode_digits_are_model_text_errors(self):
        for text in ["UD: {²}", "UD: {0}\nF: {²}\nL: { }\na: 0", "UD: {0}\nF: { }\nL: {(0,²)}\na: 0",
                     "UD: {0}\nF: { }\nL: { }\na: ²", "UD: {٠}", "UD: {0}\nF: { }\nL: { }\na: ０"]:
            with self.assertRaises(ModelTextError, msg=text):
                parse_model_text(text, self.SIG)

    def test_leading_zeros_are_refused_everywhere(self):
        for text in ["UD: {0}\nF: { }\nL: { }\na: 00", "UD: {0}\nF: { }\nL: {(0,00)}\na: 0",
                     "UD: {0}\nF: {00}\nL: { }\na: 0", "UD: {00}\nF: { }\nL: { }\na: 0",
                     "UD: {0}\nF: { }\nL: { }\na: ００"]:
            with self.assertRaises(ModelTextError, msg=text):
                parse_model_text(text, self.SIG)


# ------------------------------------------------------------------ finding 6

class F6CommasInsideBrackets(unittest.TestCase):
    def test_own_task_keeps_terms_together(self):
        self.assertEqual(len(own_task("consistent", "∃x∃yL(x,y)").premises), 1)
        t = own_task("invalid", "L(a,b), Fa ∴ ∃x∃yL(x,y)")
        self.assertEqual((len(t.premises), t.conclusion), (2, parse("∃x∃yL(xy)")))

    def test_parse_problem_splits_only_at_the_top(self):
        kind, formulas, _ = parse_problem("[P ∧ Q], (R ∨ S)")
        self.assertEqual((kind, len(formulas)), ("set", 2))


# ------------------------------------------------------------------ finding 7

class F7ShownModelsFitTheEditor(unittest.TestCase):
    def test_the_reported_model_is_printed_within_the_cap_and_reads_back(self):
        task = own_task("consistent", "∃x∃y∃z(x≠y∧x≠z∧y≠z∧F(xyzxyz))")
        known = find_model(task)
        self.assertEqual(known.status, "found")
        sig = signature(list(task.sentences))
        text = format_model(known.model, sig)
        self.assertLessEqual(len(text), MAX_MODEL_TEXT)
        self.assertEqual(parse_model_text(text, sig), known.model)

    def test_a_model_too_long_even_compact_is_said_to_be(self):
        from phl245.logic.modeltext import editor_text
        sig = signature(parse("∃x∃y∃z∃w∃v∃u F(xyzwvu)"))
        m = Model(4, {"F": set(itertools.product(range(4), repeat=6))})
        text, problem = editor_text(m, sig)
        self.assertGreater(len(text), MAX_MODEL_TEXT)
        self.assertIn(f"{MAX_MODEL_TEXT:,}", problem)
        small = Model(2, {"F": {(0,) * 6}})
        self.assertEqual(editor_text(small, sig), (format_model(small, sig), None))
        big = Model(5, {"F": set()})
        self.assertIn(f"at most {MAX_UD}", editor_text(big, sig)[1])


# ------------------------------------------------------------------ finding 8

class F8MalformedIdsDoNotCrash(unittest.TestCase):
    def test_model_problem_ids(self):
        vc.errors.clear()
        self.addCleanup(vc.errors.clear)
        with tempfile.TemporaryDirectory() as folder:
            path = os.path.join(folder, "models.json")
            with open(path, "w", encoding="utf-8") as fh:
                json.dump({"problems": [{"id": [], "group": "Practice", "kind": "consistent",
                                         "sentences": ["∃xFx"], "ud": 1, "source": "app", "level": 1},
                                        {"id": {"a": 1}, "group": "Practice", "kind": "consistent",
                                         "sentences": ["∃xFx"], "ud": 1, "source": "app", "level": 1}]}, fh)
            vc.check_models(path, set(), None)
        self.assertEqual(sum("id must be text" in e for e in vc.errors), 2, vc.errors)

    def test_unit_item_ids(self):
        drill = {**pdrill(), "id": ["u9-d1"]}
        errors = check_drills(drill, {**pdrill(), "id": {"x": 1}})
        self.assertEqual(sum("must start with 'u9-'" in e for e in errors), 2, errors)


# ------------------------------------------------------------------ finding 9

class F9AppModelsAtTheirStatedSize(unittest.TestCase):
    def problems(self, *items):
        vc.errors.clear()
        self.addCleanup(vc.errors.clear)
        with tempfile.TemporaryDirectory() as folder:
            path = os.path.join(folder, "models.json")
            with open(path, "w", encoding="utf-8") as fh:
                json.dump({"problems": list(items)}, fh)
            vc.check_models(path, set(), None)
        return list(vc.errors)

    def app(self, sentences, ud, kind="consistent", **kw):
        p = {"id": "mdl-p", "group": "Practice", "kind": kind, "ud": ud, "source": "app", "level": 1, **kw}
        if kind == "consistent":
            p["sentences"] = sentences
        return p

    def test_no_model_at_all(self):
        errors = self.problems(self.app(["P∧∼P"], 2))
        self.assertTrue(any("exactly 2 members" in e for e in errors), errors)

    def test_a_model_only_at_another_size(self):
        errors = self.problems(self.app(["∀x∀y x=y"], 2))
        self.assertTrue(any("exactly 2 members" in e for e in errors), errors)
        self.assertEqual(self.problems(self.app(["∀x∀y x=y"], 1)), [])
        errors = self.problems(self.app([], 1, kind="invalid", premises=["∃x∃y x≠y"], conclusion="Fa"))
        self.assertTrue(any("exactly 1 member" in e for e in errors), errors)


# ------------------------------------------------------------------ finding 10

class F10NothingIsSilentlyDropped(unittest.TestCase):
    def test_stray_places_on_a_sentence_letter_or_the_ud(self):
        for text in ["UD:{0}; P99:T", "UD:{0}; P1:T", "UD2:{0}; P:T"]:
            with self.assertRaises(ModelTextError, msg=text):
                parse_model_text(text, signature(parse("P")))
        self.assertTrue(check_model(Task("consistent", (parse("P"),), None, None),
                                    parse_model_text("UD:{0}; P⁰:T", signature(parse("P")))).ok)

    def test_empty_places_between_commas(self):
        sig = signature(parse("∀x∼Fx ∧ ∃x∃yL(xy)"))
        for value in ["{,}", "{0,,1}", "{,0}", "{0,}"]:
            with self.assertRaises(ModelTextError, msg=value):
                parse_model_text(f"UD:{{0,1}}; F:{value}; L:{{ }}", sig)
        for value in ["{(0,,1)}", "{(,0,1)}", "{(0,1,)}", "{(0,1),,(1,1)}"]:
            with self.assertRaises(ModelTextError, msg=value):
                parse_model_text(f"UD:{{0,1}}; F:{{ }}; L:{value}", sig)
        with self.assertRaises(ModelTextError):
            parse_model_text("UD:{0,,1}; F:{ }; L:{ }", sig)
        m = parse_model_text("UD:{0, 1}; F:{0 1}; L:{(0 1) (1,0)}", sig)       # spaces still separate
        self.assertEqual(m.preds["L"], frozenset({(0, 1), (1, 0)}))


# ------------------------------------------------------------------ finding 11

class F11FeedbackKnowsTheEditorLimit(unittest.TestCase):
    def test_a_known_model_too_big_to_type_is_said_to_be(self):
        from phl245.logic.modeltask import existence_hint
        combos = ["000", "001", "010", "011", "100"]
        sentences = ", ".join("∃x(" + " ∧ ".join(("" if b == "1" else "∼") + p + "x"
                                                  for p, b in zip("FGH", c)) + ")" for c in combos)
        task = own_task("consistent", sentences)
        known = find_model(task)
        self.assertEqual((known.status, known.model.size), ("found", 5))
        hint = existence_hint(known)
        self.assertIn(f"at most {MAX_UD}", hint)
        self.assertNotIn("keep trying", hint)
        self.assertNotIn("smallest", hint)
        small = find_model(own_task("consistent", "∃xFx"))
        self.assertIn("keep trying", existence_hint(small))


if __name__ == "__main__":
    unittest.main()
