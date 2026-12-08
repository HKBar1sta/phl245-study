"""One unit: notes, flashcards, quiz, symbolization drills and its videos."""

from __future__ import annotations

import random

from .common import (Adw, Gtk, card_box, clear, label, scrolled_clamp, source_footer)
from .formula_entry import FormulaEntry
from .videos import VideosPage
from .. import data
from ..logic.practice import is_predicate_drill, judge_drill, scheme_rows
from ..logic.syntax import parse, show

NEW_PER_SESSION = 10

# How each verdict of a drill looks, and whether it is saved as an attempt (and as right or wrong).
# 'unverified' (predicate drills outside the monadic fragment: no difference found in small models,
# which proves nothing) has a neutral look and is never saved, so it can never count as correct.
VERDICT_STYLE = {"right": "verdict-good", "correct": "verdict-good", "wrong": "verdict-bad",
                 "error": "verdict-bad", "unverified": "verdict-neutral"}
RECORDED = {"right": True, "correct": True, "wrong": False}

# In-memory predicate drills for the page self-test (not content: never shown to a student). The
# first is monadic, so an unlisted equivalent answer is decided exactly and is 'correct'; the second
# has a two-place predicate, where an unlisted equivalent answer stays 'unverified'.
SELFTEST_PREDICATE_DRILL = {
    "id": "selftest-predicate", "english": "Every frog is green.",
    "scheme": {"F1": "{1} is a frog", "G1": "{1} is green"}, "answer": "∀x(Fx → Gx)",
    "explain": "Self-test item.", "source": "app", "certainty": "clear", "cite": []}
SELFTEST_PREDICATE_ATTEMPTS = [("∀y(Fy → Gy)", "correct"), ("∀x(Fx ∧ Gx)", "wrong"),
                               ("∼∃x(Fx ∧ ∼Gx)", "correct"), ("∀x(Fdx → Gx)", "error"),
                               ("∀x(Fx → Gy)", "error")]
SELFTEST_RELATION_DRILL = {
    "id": "selftest-relation", "english": "Every frog loves something.",
    "scheme": {"F1": "{1} is a frog", "L2": "{1} loves {2}"}, "answer": "∀x(Fx → ∃yL(xy))",
    "explain": "Self-test item.", "source": "app", "certainty": "clear", "cite": []}
SELFTEST_RELATION_ATTEMPTS = [("∼∃x(Fx ∧ ∀y∼L(xy))", "unverified"), ("∀x(Fx → ∃yL(yx))", "wrong")]
# An operation symbol (a1: the cousin of {1}) and a name: not monadic, so an equivalent sentence that is
# not listed stays unverified; a name used as an operation symbol is an error.
SELFTEST_OPERATION_DRILL = {
    "id": "selftest-operation", "english": "Tom's cousin likes Tom.",
    "scheme": {"L2": "{1} likes {2}", "a1": "the cousin of {1}", "e": "Tom"}, "answer": "L(a(e)e)",
    "explain": "Self-test item.", "source": "app", "certainty": "clear", "cite": []}
SELFTEST_OPERATION_ATTEMPTS = [("L(a(e)e)", "correct"), ("L(ea(e))", "wrong"),
                               ("∃x(x=a(e) ∧ L(xe))", "unverified"), ("L(ae)", "error")]
SELFTEST_PREDICATE_CASES = [(SELFTEST_PREDICATE_DRILL, SELFTEST_PREDICATE_ATTEMPTS),
                            (SELFTEST_RELATION_DRILL, SELFTEST_RELATION_ATTEMPTS),
                            (SELFTEST_OPERATION_DRILL, SELFTEST_OPERATION_ATTEMPTS)]


def card_counts(store, unit: int):
    content = data.load_unit(unit)
    if not content:
        return None
    ids = [c["id"] for c in content.get("cards", [])]
    due, new = store.due_ids(ids)
    return len(due), len(new), len(ids)


# ------------------------------------------------------------------------- notes

class NotesView(Gtk.Box):
    def __init__(self, win, content: dict):
        super().__init__(orientation=Gtk.Orientation.VERTICAL)
        self.win = win
        sections = content.get("sections", [])
        body = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=10)
        self.scroller = scrolled_clamp(body, 780)
        self.anchors = []

        jump = Gtk.DropDown.new_from_strings([s["heading"] for s in sections] or ["(no sections)"])
        jump.set_tooltip_text("Jump to a section")
        jump.connect("notify::selected", lambda dd, _p: self._jump(dd.get_selected()))
        bar = Gtk.Box(spacing=8, margin_top=6, margin_bottom=2, margin_start=12, margin_end=12)
        bar.append(label("Section", "dim-label", wrap=False))
        bar.append(jump)
        self.append(bar)
        self.append(self.scroller)

        for s in sections:
            head = label(s["heading"], "title-2", "notes-section")
            body.append(head)
            self.anchors.append(head)
            for block in s["blocks"]:
                body.append(self._block(block))
        self.body = body

    def _jump(self, index: int) -> None:
        if index >= len(self.anchors):
            return
        ok, rect = self.anchors[index].compute_bounds(self.body)
        if ok:
            self.scroller.get_vadjustment().set_value(max(0, rect.get_y() - 6))

    def _block(self, b: dict) -> Gtk.Widget:
        kind = b["type"]
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=4)
        if kind == "text":
            box.append(label(b["text"], selectable=True))
        elif kind == "list":
            for item in b["items"]:
                row = Gtk.Box(spacing=8)
                row.append(Gtk.Label(label="•", valign=Gtk.Align.START))
                row.append(label(item, selectable=True, hexpand=True))
                box.append(row)
        elif kind == "formula":
            parts = [label(f, "formula", selectable=True) for f in b["formulas"]]
            if b.get("caption"):
                parts.append(label(b["caption"], "dim-label"))
            box.append(card_box(*parts, spacing=4))
        elif kind == "table":
            grid = Gtk.Grid(column_spacing=18, row_spacing=6)
            for c, text in enumerate(b["head"]):
                grid.attach(label(text, "heading"), c, 0, 1, 1)
            for r, row in enumerate(b["rows"], 1):
                for c, text in enumerate(row):
                    grid.attach(label(text, selectable=True, hexpand=True, yalign=0), c, r, 1, 1)
            box.append(card_box(grid))
        elif kind == "example":
            parts = [label("Example", "caption-heading", "dim-label"), label(b["prompt"], selectable=True)]
            for n, step in enumerate(b.get("steps", []), 1):
                parts.append(label(f"{n}. {step}", selectable=True))
            parts.append(label(f"Answer: {b['answer']}", "heading", selectable=True))
            box.append(card_box(*parts, spacing=4))
        footer = source_footer(self.win, b)
        if footer:
            box.append(footer)
        return box


# -------------------------------------------------------------------- flashcards

class CardsView(Gtk.Box):
    def __init__(self, win, unit: int, content: dict):
        super().__init__(orientation=Gtk.Orientation.VERTICAL)
        self.win, self.unit = win, unit
        self.cards = {c["id"]: c for c in content.get("cards", [])}
        self.queue: list[str] = []
        self.done = 0
        self.revealed = False
        self.body = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=14)
        self.append(scrolled_clamp(self.body, 640))

        keys = Gtk.ShortcutController(scope=Gtk.ShortcutScope.MANAGED)
        for trigger, fn in (("space", self.reveal), ("1", lambda: self.grade("again")),
                            ("2", lambda: self.grade("hard")), ("3", lambda: self.grade("good")),
                            ("4", lambda: self.grade("easy"))):
            keys.add_shortcut(Gtk.Shortcut.new(
                Gtk.ShortcutTrigger.parse_string(trigger),
                Gtk.CallbackAction.new(lambda _w, _a, fn=fn: (fn(), True)[1])))
        self.add_controller(keys)
        self.show_start()

    def show_start(self) -> None:
        clear(self.body)
        self.queue = []
        ids = list(self.cards)
        due, new = self.win.store.due_ids(ids)
        page = Adw.StatusPage(
            title="Flashcards", icon_name="view-paged-symbolic",
            description=f"{len(due)} due for review · {len(new)} not seen yet · {len(ids)} in this unit")
        buttons = Gtk.Box(spacing=8, halign=Gtk.Align.CENTER)
        if due or new:
            n_new = min(len(new), NEW_PER_SESSION)
            start = Gtk.Button(label=f"Study {len(due) + n_new} cards")
            start.add_css_class("suggested-action")
            start.add_css_class("pill")
            start.connect("clicked", lambda *_: self.start(due + new[:n_new]))
            buttons.append(start)
        every = Gtk.Button(label="Go through all cards")
        every.add_css_class("pill")
        every.connect("clicked", lambda *_: self.start(ids))
        buttons.append(every)
        page.set_child(buttons)
        self.body.append(page)

    def start(self, ids: list[str]) -> None:
        if not ids:
            return
        self.queue = list(ids)
        self.done = 0
        self.total = len(ids)
        self.show_card()

    def show_card(self) -> None:
        clear(self.body)
        if not self.queue:
            page = Adw.StatusPage(title="Session finished", icon_name="object-select-symbolic",
                                  description=f"{self.done} cards reviewed.")
            back = Gtk.Button(label="Back", halign=Gtk.Align.CENTER)
            back.add_css_class("pill")
            back.connect("clicked", lambda *_: self.show_start())
            page.set_child(back)
            self.body.append(page)
            self.win.state_changed(self)
            return
        self.revealed = False
        card = self.cards[self.queue[0]]
        self.body.append(label(f"Card {self.done + 1} of {self.total}", "dim-label", wrap=False))
        self.face = card_box(label(card["front"], "card-face", selectable=True))
        self.body.append(self.face)
        self.actions = Gtk.Box(spacing=8, halign=Gtk.Align.CENTER)
        show_btn = Gtk.Button(label="Show answer", tooltip_text="Space")
        show_btn.add_css_class("suggested-action")
        show_btn.add_css_class("pill")
        show_btn.connect("clicked", lambda *_: self.reveal())
        self.actions.append(show_btn)
        self.body.append(self.actions)
        show_btn.grab_focus()

    def reveal(self) -> None:
        if not self.queue or self.revealed:
            return
        self.revealed = True
        card = self.cards[self.queue[0]]
        self.face.inner.append(Gtk.Separator())
        self.face.inner.append(label(card["back"], "card-face", selectable=True))
        footer = source_footer(self.win, card)
        if footer:
            self.face.inner.append(footer)
        clear(self.actions)
        for n, (grade, text, tip) in enumerate(
                (("again", "Again", "I did not know it: show it again this session"),
                 ("hard", "Hard", "I got it with effort"),
                 ("good", "Good", "I knew it"),
                 ("easy", "Easy", "Too easy: wait longer before showing it again")), 1):
            btn = Gtk.Button(label=text, tooltip_text=f"{tip} (key {n})")
            btn.add_css_class("pill")
            if grade == "good":
                btn.add_css_class("suggested-action")
            btn.connect("clicked", lambda _b, g=grade: self.grade(g))
            self.actions.append(btn)

    def grade(self, grade: str) -> None:
        if not self.queue or not self.revealed:
            return
        cid = self.queue[0]
        self.win.store.review(cid, grade)         # save first: if it fails the queue is unchanged
        self.queue.pop(0)
        self.win.state_changed(self)              # Today's counts change with every review
        if grade == "again":
            self.queue.append(cid)
        else:
            self.done += 1
        self.show_card()

    def selftest(self) -> None:
        ids = list(self.cards)[:2]
        if not ids:
            return
        self.start(ids)
        self.reveal()
        # a review that cannot be saved must leave the queue as it was
        store, waiting = self.win.store, len(self.queue)

        def broken(*_a, **_k):
            raise RuntimeError("cannot save")

        store.review = broken
        try:
            self.grade("easy")
            raise AssertionError("the grade should have failed")
        except RuntimeError:
            pass
        finally:
            del store.review
        assert len(self.queue) == waiting and self.revealed
        cid = self.queue[0]
        self.grade("good")               # (the self-test runs on a throwaway data folder)
        assert store.card(cid) is not None and len(self.queue) == waiting - 1
        self.show_start()


# -------------------------------------------------------------------------- quiz

class QuizView(Gtk.Box):
    def __init__(self, win, unit: int, content: dict):
        super().__init__(orientation=Gtk.Orientation.VERTICAL)
        self.win, self.unit = win, unit
        self.questions = content.get("quiz", [])
        self.body = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=14)
        self.append(scrolled_clamp(self.body, 680))
        self.show_start()

    def show_start(self, last: str = "") -> None:
        clear(self.body)
        n = len(self.questions)
        page = Adw.StatusPage(title="Quiz", icon_name="checkbox-checked-symbolic",
                              description=(last + "\n\n" if last else "") + f"{n} questions in this unit")
        buttons = Gtk.Box(spacing=8, halign=Gtk.Align.CENTER)
        if n > 10:
            ten = Gtk.Button(label="10 random questions")
            ten.add_css_class("suggested-action")
            ten.add_css_class("pill")
            ten.connect("clicked", lambda *_: self.start(random.sample(self.questions, 10)))
            buttons.append(ten)
        if n:
            every = Gtk.Button(label=f"All {n} questions")
            every.add_css_class("pill")
            every.connect("clicked", lambda *_: self.start(list(self.questions)))
            buttons.append(every)
        page.set_child(buttons)
        self.body.append(page)

    def start(self, questions: list[dict]) -> None:
        self.run = questions
        self.index = 0
        self.score = 0
        self.show_question()

    def show_question(self) -> None:
        clear(self.body)
        if self.index >= len(self.run):
            self.show_start(f"Last quiz: {self.score} of {len(self.run)} correct")
            self.win.state_changed(self)
            return
        q = self.run[self.index]
        self.body.append(label(f"Question {self.index + 1} of {len(self.run)}", "dim-label", wrap=False))
        self.body.append(label(q["prompt"], "title-4", selectable=True))
        if q["type"] == "mc":
            # the content file lists options in a fixed order; show them shuffled
            self.order = random.sample(range(len(q["options"])), len(q["options"]))
            options = [q["options"][i] for i in self.order]
        else:
            self.order = [0, 1]
            options = ["True", "False"]
        self.options = options
        self.choice = None
        self.radios = []
        group = None
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=6)
        for i, text in enumerate(options):
            radio = Gtk.CheckButton()
            radio.set_child(label(text))
            radio.update_property([Gtk.AccessibleProperty.LABEL], [text])
            if group:
                radio.set_group(group)
            group = group or radio
            radio.connect("toggled", self._picked, i)
            self.radios.append(radio)
            box.append(radio)
        self.body.append(box)
        self.check_btn = Gtk.Button(label="Check", halign=Gtk.Align.START, sensitive=False)
        self.check_btn.add_css_class("suggested-action")
        self.check_btn.add_css_class("pill")
        self.check_btn.connect("clicked", lambda *_: self.check())
        self.body.append(self.check_btn)
        self.feedback = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=8)
        self.body.append(self.feedback)

    def _picked(self, radio, i: int) -> None:
        if radio.get_active():
            self.choice = i
            self.check_btn.set_sensitive(True)

    def correct_index(self, q: dict) -> int:
        """Position, among the options as shown, of the right one."""
        if q["type"] == "mc":
            return self.order.index(q["answer"])
        return 0 if q["answer"] else 1

    def check(self) -> None:
        if self.choice is None:
            return
        q = self.run[self.index]
        right = self.correct_index(q)
        ok = self.choice == right
        self.score += ok
        self.win.store.record_attempt("quiz", q["id"], self.unit, ok)
        for radio in self.radios:
            radio.set_sensitive(False)
        self.check_btn.set_visible(False)
        options = self.options
        verdict = label("Correct" if ok else f"Not quite. The answer is: {options[right]}",
                        "verdict-good" if ok else "verdict-bad")
        parts = [verdict, label(q["explain"], selectable=True)]
        footer = source_footer(self.win, q)
        if footer:
            parts.append(footer)
        self.feedback.append(card_box(*parts))
        nxt = Gtk.Button(label="Next" if self.index + 1 < len(self.run) else "Finish",
                         halign=Gtk.Align.START)
        nxt.add_css_class("suggested-action")
        nxt.add_css_class("pill")
        nxt.connect("clicked", lambda *_: self._next())
        self.feedback.append(nxt)
        nxt.grab_focus()

    def _next(self) -> None:
        self.index += 1
        self.show_question()

    def selftest(self) -> None:
        if not self.questions:
            return
        self.start(self.questions[:2])
        q = self.run[0]
        self.radios[self.correct_index(q)].set_active(True)
        assert self.choice == self.correct_index(q)
        self.show_start()


# ------------------------------------------------------------------------ drills

class DrillsView(Gtk.Box):
    def __init__(self, win, unit: int, content: dict):
        super().__init__(orientation=Gtk.Orientation.VERTICAL)
        self.win, self.unit = win, unit
        self.drills = content.get("drills", [])
        self.index = 0
        self.last_verdict = None
        self.body = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=12)
        self.append(scrolled_clamp(self.body, 680))
        self.show_drill()

    def show_drill(self) -> None:
        clear(self.body)
        d = self.drills[self.index]
        nav = Gtk.Box(spacing=8)
        prev = Gtk.Button(icon_name="go-previous-symbolic", tooltip_text="Previous sentence",
                          sensitive=self.index > 0)
        prev.connect("clicked", lambda *_: self.move(-1))
        nxt = Gtk.Button(icon_name="go-next-symbolic", tooltip_text="Next sentence",
                         sensitive=self.index + 1 < len(self.drills))
        nxt.connect("clicked", lambda *_: self.move(1))
        nav.append(prev)
        nav.append(label(f"Sentence {self.index + 1} of {len(self.drills)}", "dim-label", wrap=False))
        nav.append(nxt)
        self.body.append(nav)
        self.body.append(label("Symbolize this sentence", "caption-heading", "dim-label"))
        self.body.append(label(d["english"], "title-3", selectable=True))
        scheme = Gtk.Grid(column_spacing=14, row_spacing=4)
        for r, (letter, meaning) in enumerate(scheme_rows(d["scheme"])):
            scheme.attach(label(f"{letter}:", "formula", wrap=False), 0, r, 1, 1)
            scheme.attach(label(meaning, hexpand=True), 1, r, 1, 1)
        self.body.append(card_box(label("Abbreviation scheme", "caption-heading", "dim-label"), scheme))
        self.entry = FormulaEntry(on_activate=self.check, placeholder="Your symbolization",
                                  predicate=is_predicate_drill(d))
        self.body.append(self.entry)
        buttons = Gtk.Box(spacing=8)
        check = Gtk.Button(label="Check")
        check.add_css_class("suggested-action")
        check.add_css_class("pill")
        check.connect("clicked", lambda *_: self.check())
        reveal = Gtk.Button(label="Show an answer")
        reveal.add_css_class("pill")
        reveal.connect("clicked", lambda *_: self.reveal())
        buttons.append(check)
        buttons.append(reveal)
        self.body.append(buttons)
        self.feedback = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=8)
        self.body.append(self.feedback)

    def move(self, step: int) -> None:
        self.index = max(0, min(len(self.drills) - 1, self.index + step))
        self.show_drill()

    def check(self) -> None:
        d = self.drills[self.index]
        text = self.entry.get_text().strip()
        if not text:
            return
        verdict, message = judge_drill(text, d)
        self.last_verdict = verdict
        clear(self.feedback)
        first, _, model = message.partition("\n")      # a 'wrong' predicate verdict ends with a model
        self.feedback.append(label(first, VERDICT_STYLE[verdict], selectable=True))
        if model:
            self.feedback.append(card_box(label(model, "formula", selectable=True), spacing=4))
        if verdict in RECORDED:
            self.win.store.record_attempt("drill", d["id"], self.unit, RECORDED[verdict])
        if RECORDED.get(verdict):
            self._explain(d)

    def reveal(self) -> None:
        clear(self.feedback)
        self._explain(self.drills[self.index])

    def _explain(self, d: dict) -> None:
        parts = [label(show(parse(d["answer"])), "formula", selectable=True)]
        if d.get("alternatives"):
            parts.append(label("Also accepted: " + "   ".join(show(parse(t)) for t in d["alternatives"]),
                               "formula", selectable=True))
        parts.append(label(d["explain"], selectable=True))
        footer = source_footer(self.win, d)
        if footer:
            parts.append(footer)
        self.feedback.append(card_box(*parts))

    def selftest(self) -> None:
        for d in self.drills:
            verdict, _ = judge_drill(d["answer"], d)
            assert verdict in ("right", "correct"), d["id"]
        self.entry.set_text("[P ∧ Q)")           # mismatched brackets: an error, not recorded
        self.check()
        assert self.feedback.get_first_child() is not None
        self.entry.set_text(show(parse(self.drills[self.index]["answer"])))
        self.check()
        self.reveal()
        self._selftest_predicate()

    def _attempts(self) -> int:
        return self.win.store.attempt_summary().get((self.unit, "drill"), (0, 0))[1]

    def _selftest_predicate(self) -> None:
        """Run in-memory predicate drills through the page: each of the four verdicts gets its own
        style, and only 'correct' and 'wrong' are saved as attempts."""
        saved = (self.drills, self.index)
        seen = set()
        try:
            for drill, attempts in SELFTEST_PREDICATE_CASES:
                self.drills, self.index = [drill], 0
                self.show_drill()
                for text, expected in attempts:
                    before = self._attempts()
                    self.entry.set_text(text)
                    self.check()
                    assert self.last_verdict == expected, (text, self.last_verdict)
                    shown = self.feedback.get_first_child()
                    assert shown.has_css_class(VERDICT_STYLE[expected]), text
                    assert self._attempts() == before + (expected in RECORDED), text
                    seen.add(expected)
            assert seen == {"correct", "wrong", "unverified", "error"}, seen
            assert VERDICT_STYLE["unverified"] not in (VERDICT_STYLE["correct"], VERDICT_STYLE["wrong"])
        finally:
            self.drills, self.index = saved
            self.show_drill()


# -------------------------------------------------------------------------- page

class UnitPage(Gtk.Box):
    def __init__(self, win, unit: int):
        super().__init__(orientation=Gtk.Orientation.VERTICAL)
        self.win, self.unit = win, unit
        self.views = []
        content = data.load_unit(unit)
        stack = Adw.ViewStack(vexpand=True)
        if content is None:
            stack.add_titled_with_icon(
                Adw.StatusPage(title="Not written yet", icon_name="document-edit-symbolic",
                               description="Notes, flashcards and quizzes for this unit have not "
                                           "been added to this version of the app. The videos "
                                           "are in the next tab."),
                "notes", "Notes", "text-x-generic-symbolic")
        else:
            self._add(stack, NotesView(win, content), "notes", "Notes", "text-x-generic-symbolic")
            if content.get("cards"):
                self._add(stack, CardsView(win, unit, content), "cards", "Flashcards",
                          "view-paged-symbolic")
            if content.get("quiz"):
                self._add(stack, QuizView(win, unit, content), "quiz", "Quiz",
                          "checkbox-checked-symbolic")
            if content.get("drills"):
                self._add(stack, DrillsView(win, unit, content), "drills", "Symbolize",
                          "edit-symbolic")
        self.videos_page = VideosPage(win, only_unit=unit)
        stack.add_titled_with_icon(self.videos_page, "videos", "Videos",
                                   "media-playback-start-symbolic")
        switcher = Adw.ViewSwitcher(stack=stack, policy=Adw.ViewSwitcherPolicy.WIDE,
                                    halign=Gtk.Align.CENTER, margin_top=6, margin_bottom=6)
        self.append(switcher)
        self.append(stack)

    def mark_stale(self) -> None:
        self.videos_page.mark_stale()

    def on_show(self) -> None:
        self.videos_page.on_show()

    def _add(self, stack, view, name, title, icon) -> None:
        stack.add_titled_with_icon(view, name, title, icon)
        self.views.append(view)

    def selftest(self) -> None:
        for view in self.views:
            if hasattr(view, "selftest"):
                view.selftest()
