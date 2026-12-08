"""phl245/content/models.json and the lecturer's own models (tests/fixtures/board_models.json).

* every problem loads; every 'invalid' and 'consistent' problem has a model within its stated UD size,
  found again here by search (nothing but the problem is stored);
* every lecture problem's sentences are on the cited board, exactly (research/frames/<video>.md);
* every board model does what the board claims, except the recorded slip, which must still fail for
  the reason given; Logic 2010's read-out agrees with the app's evaluation."""
import json
import os
import re
import unittest

from phl245.logic.models import evaluate, find_difference, signature
from phl245.logic.modeltask import check_model, find_model, load_problems, targets, task_of
from phl245.logic.modeltext import parse_model_text
from phl245.logic.syntax import Pred, parse, subformulas

HERE = os.path.dirname(__file__)
FRAMES = os.path.join(HERE, "..", "..", "research", "frames")
FIXTURE = os.path.join(HERE, "fixtures", "board_models.json")


# The board transcriptions live outside app/ (research/frames); a copy of the app without them, such as
# the public repository, skips the checks that read them.
needs_boards = unittest.skipUnless(os.path.isdir(FRAMES), "research/frames (board transcriptions) is not here")


def squeeze(text: str) -> str:
    return text.replace(" ", "").replace("~", "∼")


# The board section each lecture problem is taken from (a heading of research/frames/<video>.md), checked
# below against the problem's citation. A new lecture problem must be added here.
BOARD_SECTIONS = {
    "mdl-abf35OSir08-inv": "## 7. Finite Abstract Models - Invalidities",
    "mdl-AaXeebepbb4-inv1": "## 7. Invalidity example 1",
    "mdl-AaXeebepbb4-inv2": "## 8. Invalidity example 2",
    "mdl-9SGItsKGms4": "## Typed text",
    "mdl-oGDzhyxMp9g": "## Typed text",
    "mdl-aKO7Th4nYg4-1": "### Problem 1",
    "mdl-RD8B0F7Muzc-inv": "## Board 3.",
    "mdl-2x3kfHOYGWg-inv": "## Typed text",
    "mdl--b-gkmfDBHU-inv": "## Typed text",
    "mdl-abf35OSir08-con": "## 5. Finite Abstract Models: consistency example",
    "mdl-Bl8xnPVtBIE": "## Typed text",
    "mdl-OCbafT5WnJ8-true": "## 9. Truth-Functional Statements",
    "mdl-OCbafT5WnJ8-all2": "## 2. Truth-Functional Expansion: Universal",
    "mdl-OCbafT5WnJ8-all3": "## 2. Truth-Functional Expansion: Universal",
    "mdl-OCbafT5WnJ8-some": "## 3. Truth-Functional Expansion: Existential",
    "mdl-OCbafT5WnJ8-nested": "## 6. Truth-Functional Expansion: Nested Quantifiers",
    "mdl-OCbafT5WnJ8-scope": "## 7. Second nested/mixed expansion",
    "mdl-RD8B0F7Muzc-A": "## Board 1.",
    "mdl-RD8B0F7Muzc-B": "## Board 2.",
    "mdl-RD8B0F7Muzc-arg": "## Board 3.",
    "mdl-RD8B0F7Muzc-order": "## Board 5.",
    "mdl-2x3kfHOYGWg-tfe": "## Typed text",
    "mdl--b-gkmfDBHU-tfe": "## Typed text",
}
# A board that writes its sentences side by side with only space between them (no full stop, comma or ∴):
# the order check below tells a missing neighbour by the separator next to it, so on such a board it
# could not see that the first or the last sentence was left out. The number of sentences the board
# shows is therefore fixed here (research/frames/RD8B0F7Muzc.md, Board 5: two sentences on one line).
SIDE_BY_SIDE = {"mdl-RD8B0F7Muzc-order": 2}
# Frames are taken every 30 seconds and a citation names the transcript paragraph, so a citation may fall
# up to a minute outside the times in the section's heading.
SLACK = 60
SEPARATORS = re.compile(r"[.,∴]*")
FORMULA_START = re.compile(r"[.,∴]+[∀∃∼(A-Za-z]")
# The sentences found must be whole formulas of the board, not parts of longer ones (review gate 3j,
# finding 6): no connective, negation, opening bracket or quantifier may stand straight before the first,
# and no binary connective straight after the last.
PART_BEFORE = re.compile(r"(?:[→↔∧∨∼(]|[∀∃][a-z])$")
PART_AFTER = re.compile(r"[→↔∧∨]")


def board_section(video: str, heading: str) -> tuple[str, list[int], bool]:
    """The text of the section of research/frames/<video>.md under the heading that starts with
    `heading` (up to the next heading of the same or a higher level), the times (seconds) in the
    heading, and whether the section runs to the end of the video (last.jpg)."""
    with open(os.path.join(FRAMES, f"{video}.md"), encoding="utf-8") as fh:
        lines = fh.read().splitlines()
    starts = [i for i, line in enumerate(lines) if line.startswith(heading)]
    assert len(starts) == 1, (video, heading, starts)
    level = len(heading) - len(heading.lstrip("#"))
    end = next((i for i in range(starts[0] + 1, len(lines))
                if lines[i].startswith("#") and len(lines[i]) - len(lines[i].lstrip("#")) <= level),
               len(lines))
    times = [int(m) * 60 + int(s) for m, s in re.findall(r"\b(\d+):(\d\d)\b", lines[starts[0]])]
    return "\n".join(lines[starts[0] + 1:end]), times, "last.jpg" in lines[starts[0]]


def in_order_on_one_board_line(section: str, sentences: list, argument) -> bool:
    """Whether the section (its lines joined, spaces dropped, ~ read as ∼) holds the sentences one after
    the other with only separators between them (. and ,; ∴ only before the last sentence: required when
    argument is True, allowed when it is None, refused when False), with no further sentence written
    straight before the first or after the last."""
    text = squeeze(section.replace("\n", " ").replace("`", " "))
    want = [squeeze(s) for s in sentences]
    start = text.find(want[0])
    while start >= 0:
        pos, ok = start + len(want[0]), True
        for n, s in enumerate(want[1:], 1):
            gap = SEPARATORS.match(text, pos).group()
            last = n == len(want) - 1
            therefore = "∴" in gap
            if not text.startswith(s, pos + len(gap)) or (therefore and not last) or \
                    (last and argument is not None and therefore != argument):
                ok = False
                break
            pos += len(gap) + len(s)
        before = text[:start]
        if ok and not re.search(r"[)A-Za-z][.,∴]+$", before) and not FORMULA_START.match(text, pos) \
                and not PART_BEFORE.search(before) and not PART_AFTER.match(text, pos):
            return True
        start = text.find(want[0], start + 1)
    return False


class Content(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.problems = load_problems()
        cls.by_id = {p["id"]: p for p in cls.problems}

    def test_every_problem_loads(self):
        self.assertEqual(len(self.by_id), len(self.problems))
        for p in self.problems:
            task_of(p)

    def test_groups_and_sources(self):
        lecture = [p for p in self.problems if p["source"] == "lecture"]
        practice = [p for p in self.problems if p["source"] == "app"]
        self.assertTrue(all(p["group"] == "From the lectures, Unit 9" and p.get("cite") and p.get("title")
                            for p in lecture))
        self.assertTrue(all(p["group"] == "Practice" and p.get("level") in (1, 2, 3) for p in practice))
        self.assertGreaterEqual(len(practice), 12)
        self.assertEqual({p["kind"] for p in practice}, {"invalid", "consistent", "expansion"})
        self.assertEqual({p["kind"] for p in lecture}, {"invalid", "consistent", "expansion"})

    def test_every_model_problem_has_a_model_within_its_size(self):
        for p in self.problems:
            t = task_of(p)
            if t.kind == "expansion":
                continue
            target, contrast, want = targets(t)
            found, coverage = find_difference(target, contrast, max_size=t.ud)
            self.assertIsNotNone(found, (p["id"], coverage.describe()))
            self.assertLessEqual(found.model.size, t.ud)
            self.assertEqual(evaluate(target, found.model), want)
            self.assertTrue(check_model(t, found.model).ok, p["id"])
            self.assertEqual(find_model(t).status, "found", p["id"])

    def test_every_app_model_problem_has_a_model_of_exactly_its_size(self):
        """The page says "The app checked that a model with <ud> members exists" (review gate 3h, 9)."""
        for p in self.problems:
            t = task_of(p)
            if p["source"] != "app" or t.kind == "expansion":
                continue
            target, contrast, want = targets(t)
            found, coverage = find_difference(target, contrast, min_size=t.ud, max_size=t.ud)
            self.assertIsNotNone(found, (p["id"], coverage.describe()))
            self.assertEqual(found.model.size, t.ud, p["id"])
            self.assertTrue(check_model(t, found.model).ok, p["id"])

    def test_hard_practice_problems_need_their_size(self):
        """Level 3 problems with a UD of 3 have no model with fewer members (exhaustive search)."""
        for p in self.problems:
            if p["source"] != "app" or p.get("level") != 3 or p.get("ud") != 3:
                continue
            t = task_of(p)
            target, contrast, _ = targets(t)
            found, coverage = find_difference(target, contrast, max_size=2)
            self.assertIsNone(found, p["id"])
            self.assertEqual(coverage.exhaustive_up_to, 2)

    @needs_boards
    def test_lecture_sentences_are_on_the_board(self):
        for p in self.problems:
            if p["source"] != "lecture":
                continue
            video = p["cite"][0]["v"]
            with open(os.path.join(FRAMES, f"{video}.md"), encoding="utf-8") as fh:
                board = squeeze(fh.read())
            for s in p.get("premises", []) + [p.get("conclusion")] + p.get("sentences", []):
                if s is not None:
                    self.assertIn(squeeze(s), board, (p["id"], s))

    @needs_boards
    def test_lecture_sentences_are_on_the_cited_board_in_order(self):
        """Each lecture problem's sentences, in their order (premises, then the conclusion after ∴), stand
        together on one line of the board section its citation points to (review gate 3h, 9)."""
        lecture = {p["id"]: p for p in self.problems if p["source"] == "lecture"}
        self.assertEqual(set(lecture), set(BOARD_SECTIONS))
        for pid, p in lecture.items():
            video, stamp = p["cite"][0]["v"], p["cite"][0]["t"]
            section, times, to_the_end = board_section(video, BOARD_SECTIONS[pid])
            minutes, seconds = stamp.split(":")
            cited = int(minutes) * 60 + int(seconds)
            if times:
                last = 10 ** 6 if to_the_end else max(times)
                self.assertTrue(min(times) - SLACK <= cited <= last + SLACK, (pid, stamp, times))
            else:                               # the typed problem statement at the start of an example
                self.assertLessEqual(cited, 5, pid)
            sentences = p.get("premises", []) + ([p["conclusion"]] if "conclusion" in p else []) \
                + p.get("sentences", [])
            argument = {"invalid": True, "consistent": False}.get(p["kind"])     # expansion: either
            self.assertTrue(in_order_on_one_board_line(section, sentences, argument), (pid, sentences))
            if pid in SIDE_BY_SIDE:
                self.assertEqual(len(sentences), SIDE_BY_SIDE[pid], pid)

    @needs_boards
    def test_side_by_side_boards_are_the_ones_listed(self):
        """A board whose sentences have no separator between them needs its count fixed in SIDE_BY_SIDE:
        there, leaving out the first sentence still passes the order check, so the count must catch it."""
        lecture = {p["id"]: p for p in self.problems if p["source"] == "lecture"}
        self.assertLessEqual(set(SIDE_BY_SIDE), set(lecture))
        for pid, p in lecture.items():
            sentences = p.get("premises", []) + ([p["conclusion"]] if "conclusion" in p else []) \
                + p.get("sentences", [])
            if len(sentences) < 2:
                continue
            section, _times, _end = board_section(p["cite"][0]["v"], BOARD_SECTIONS[pid])
            argument = {"invalid": True, "consistent": False}.get(p["kind"])
            unseen = in_order_on_one_board_line(section, sentences[1:], argument)
            self.assertEqual(unseen, pid in SIDE_BY_SIDE, (pid, "first sentence left out"))

    def test_the_order_check_catches_a_reordering(self):
        section = "Argument: `Fa∧Ma.  ∀x(Mx∨Hx).  ∼∀x(Fx↔Hx).  ∴ ∀x(Fx→Mx)`"
        good = ["Fa∧Ma", "∀x(Mx∨Hx)", "∼∀x(Fx↔Hx)", "∀x(Fx→Mx)"]
        self.assertTrue(in_order_on_one_board_line(section, good, True))
        for bad in (["∀x(Mx∨Hx)", "Fa∧Ma", "∼∀x(Fx↔Hx)", "∀x(Fx→Mx)"],        # premises swapped
                    ["∀x(Mx∨Hx)", "∼∀x(Fx↔Hx)", "∀x(Fx→Mx)"],                # first premise left out
                    ["Fa∧Ma", "∼∀x(Fx↔Hx)", "∀x(Fx→Mx)"],                    # a middle one left out
                    ["Fa∧Ma", "∀x(Mx∨Hx)", "∼∀x(Fx↔Hx)"],                    # the conclusion left out
                    ["Fa∧Ma", "∀x(Mx∨Hx)", "∀x(Fx→Mx)", "∼∀x(Fx↔Hx)"]):      # conclusion as a premise
            self.assertFalse(in_order_on_one_board_line(section, bad, True), bad)
        self.assertFalse(in_order_on_one_board_line(section, good, False))      # not a set

    def test_the_order_check_refuses_a_part_of_a_formula(self):
        section = "Typed: `∃xFx→∼∀y(Fy↔Gy)`\nnext line"
        self.assertTrue(in_order_on_one_board_line(section, ["∃xFx→∼∀y(Fy↔Gy)"], None))
        for part in ("∃xFx", "∼∀y(Fy↔Gy)", "∀y(Fy↔Gy)", "Fx→∼∀y(Fy↔Gy)", "Fy↔Gy"):
            self.assertFalse(in_order_on_one_board_line(section, [part], None), part)
        # Known limit: a part that the transcriber's own remarks quote by itself still passes. Section 7
        # of research/frames/OCbafT5WnJ8.md says "no brackets around the `∃xFx`", so ["∃xFx"] would pass
        # for mdl-OCbafT5WnJ8-scope; the check reads the section's text, not only the board's lines.

    def test_no_sentence_letter_used_as_a_predicate(self):
        # Logic 2010's demo problem 2 uses R as a predicate letter; this course keeps R for sentence
        # letters, so that problem is not in the file (and could not parse).
        for p in self.problems:
            for f in task_of(p).sentences:
                self.assertFalse(any(isinstance(g, Pred) and g.name == "R" for g in subformulas(f)))
        self.assertNotIn("Inval 4.6", json.dumps(self.problems))


class BoardModels(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with open(FIXTURE, encoding="utf-8") as fh:
            cls.fixture = json.load(fh)
        cls.by_id = {p["id"]: p for p in load_problems()}

    def model_for(self, entry):
        t = task_of(self.by_id[entry["problem"]])
        return t, parse_model_text(entry["model"], signature(t.sentences))

    def test_each_board_model_does_what_the_board_claims(self):
        results = {}
        for entry in self.fixture["models"]:
            t, m = self.model_for(entry)
            want_kind = {"invalid": "invalid", "consistent": "consistent"}[entry["claims"]]
            self.assertEqual(t.kind, want_kind, entry["id"])
            ok = check_model(t, m).ok
            results[entry["id"]] = ok
            if entry["expect"] == "pass":
                self.assertTrue(ok, entry["id"])
            else:
                self.assertEqual(entry["expect"], "fail")
                self.assertTrue(entry.get("why"), entry["id"])
                self.assertFalse(ok, f"{entry['id']}: recorded as a board slip but it now passes")
        self.assertEqual(sum(1 for ok in results.values() if not ok), 1)
        self.assertGreaterEqual(len(results), 13)

    def test_the_slip_fails_for_the_reason_recorded(self):
        entry = next(e for e in self.fixture["models"] if e["expect"] == "fail")
        self.assertEqual(entry["id"], "AaXeebepbb4-1-final")
        t, m = self.model_for(entry)
        r = check_model(t, m)
        self.assertTrue(all(line.as_needed for line in r.lines[:-1]))      # the premises are true
        self.assertTrue(r.lines[-1].value)                                    # the conclusion is true too

    def test_logic_2010_readout(self):
        for entry in self.fixture["readouts"]:
            t, m = self.model_for(entry)
            self.assertEqual([evaluate(f, m) for f in t.sentences], entry["values"], entry["id"])

    def test_every_lecture_model_problem_has_a_board_model(self):
        boards = {e["problem"] for e in self.fixture["models"]}
        for pid, p in self.by_id.items():
            if p["source"] == "lecture" and p["kind"] != "expansion":
                self.assertIn(pid, boards)


if __name__ == "__main__":
    unittest.main()
