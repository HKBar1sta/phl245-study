"""The Models page (Unit 9): give a finite model that shows an argument invalid or a set consistent, or
type the truth-functional expansion of a sentence over a small universe.

The app never shows a model or an expansion unless the student asks ("Show one model", "Show the
expansion"), and labels it as the app's. What it says about whether a model exists never goes beyond what
it established (phl245/logic/modeltask.py)."""

from __future__ import annotations

import sqlite3

from .common import Adw, Gtk, card_box, clear, label, scrolled_clamp, source_footer
from .formula_entry import FormulaEntry
from ..drafts import pack, unpack
from ..logic.models import signature
from ..logic.modeltask import (CheckTooLarge, Existence, Task, check_model, describe_kind, existence_hint,
                               find_model, load_problems, own_task, task_of, title)
from ..logic.modeltext import MAX_UD, ModelTextError, editor_text, letters_help, parse_model_text, skeleton
from ..logic.syntax import ParseError, show
from ..logic.tfe import MAX_UD as EXPANSION_MAX_UD
from ..logic.tfe import expansion_steps, grade_expansion

KIND_NAMES = {"invalid": "Invalid", "consistent": "Consistent", "expansion": "Expansion"}
OWN_KINDS = [("invalid", "Show an argument invalid"),
             ("consistent", "Show a set consistent (one sentence: make it true)"),
             ("expansion", "Expand over a UD")]
OWN_GROUP = "Your own sentences"
DRAFT_PREFIX = "models:"
FORMAT_HELP = ("One line per letter, as the lecturer writes a model: UD: {0, 1} first, then each "
               "predicate letter with its set (F: {0, 1}; a two-place letter takes ordered pairs, "
               "L: {(0,0), (0,1)}; an empty one is F: { }), each name letter with one member and no "
               "braces (a: 0), each sentence letter with T or F (P: T). Members are 0, 1, 2 …; at most "
               f"{MAX_UD}. Identity is never written into a model.")
EXPANSION_HELP = ("Write the members' numerals straight after the predicate letter: F0, G(01). Keep the "
                  "main connective of the sentence and bracket each part. Keyboard forms: ~ & | -> <->.")


def expansion_summary(verdicts: list) -> tuple:
    """The line above the expansion answers and its look (True good, False bad, None neither). An answer
    the app could not grade ('too_big') is counted as not graded, never as wrong (review gate 3j, 1)."""
    total = len(verdicts)
    right = sum(v == "correct" for v in verdicts)
    ungraded = sum(v == "too_big" for v in verdicts)
    unread = sum(v == "error" for v in verdicts)         # nothing entered, or not readable as typed
    if unread and right + unread == total and not ungraded:
        return (("Nothing to grade yet" if total == unread else f"{right} of {total} expansions right so far")
                + ": see the note under each answer that could not be read."), False
    if unread:
        graded = total - ungraded - unread
        start = (f"{right} of {graded} graded expansion{'s' if graded != 1 else ''} right" if graded
                 else "No expansion was graded")
        return (f"{start}; {unread} could not be read"
                + (f" and {ungraded} could not be graded, which does not mean wrong" if ungraded else "")
                + "; see the notes under each one."), False
    if right == total:
        return ("Correct: every expansion is right." if total > 1 else "Correct."), True
    if ungraded == total:
        if total == 1:
            return ("The app could not grade this expansion: that does not mean it is wrong. See the "
                    "note under it; nothing was recorded."), None
        return ("The app could not grade these expansions: that does not mean they are wrong. See the "
                "notes under them; nothing was recorded."), None
    text = f"{right} of {total - ungraded} graded expansion{'s' if total - ungraded > 1 else ''} right"
    if ungraded:
        text += f"; {ungraded} could not be graded, which does not mean wrong (nothing was recorded)"
    return text + "; see the notes under each one.", (None if right == total - ungraded else False)


class ModelsPage(Gtk.Box):
    def __init__(self, win):
        super().__init__(orientation=Gtk.Orientation.VERTICAL)
        self.win = win
        self.problems = load_problems()
        self.own: dict | None = None
        self.problem: dict | None = None
        self.task: Task | None = None
        self.existence: dict[str, Existence] = {}       # problem id -> what the search established
        self._syncing = False
        self._building = False
        self._save_error = ""
        self._unsaved: dict[str, str] = {}
        self.buffer: Gtk.TextBuffer | None = None
        self.entries: list[FormulaEntry] = []
        self.statuses: list[Gtk.Label] = []
        self.last_check = None
        bar = Gtk.Box(spacing=8, margin_top=8, margin_bottom=4, margin_start=12, margin_end=12)
        self.chooser = Gtk.DropDown.new_from_strings([self.chooser_text(p) for p in self.problems])
        self.chooser.set_tooltip_text("Problem")
        self.chooser.update_property([Gtk.AccessibleProperty.LABEL], ["Problem"])
        self.chooser.set_hexpand(True)
        self.chooser.set_factory(_label_factory(ellipsize=True))     # the button: shortened to fit
        self.chooser.set_list_factory(_label_factory(ellipsize=False))  # the list: every title in full
        self.chooser.connect("notify::selected", lambda *_: self.chosen())
        bar.append(self.chooser)
        own = Gtk.Button(label="Your own sentences…")
        own.connect("clicked", lambda *_: self.ask_own())
        bar.append(own)
        self.append(bar)
        self.body = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=10)
        self.append(scrolled_clamp(self.body, 900))
        self.load(self.problems[0])

    @staticmethod
    def chooser_text(p: dict) -> str:
        return f"{p['group']}: {KIND_NAMES[p['kind']]}: {title(p)}"

    # ------------------------------------------------------------------ problems
    def chosen(self) -> None:
        if self._syncing:
            return
        index = self.chooser.get_selected()
        if index < len(self.problems):
            self.load(self.problems[index])
        elif self.own is not None:
            self.load(self.own)

    def sync_chooser(self) -> None:
        model = self.chooser.get_model()
        count = len(self.problems)
        if self.problem is self.own and self.own is not None:
            text = self.chooser_text(self.own)
            if model.get_n_items() > count:
                model.splice(count, model.get_n_items() - count, [text])
            else:
                model.append(text)
            index = count
        else:
            index = next((i for i, p in enumerate(self.problems) if p is self.problem), None)
            if index is None:
                return
        if self.chooser.get_selected() != index:
            self._syncing = True
            try:
                self.chooser.set_selected(index)
            finally:
                self._syncing = False

    def ask_own(self) -> None:
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=8)
        kinds = Gtk.DropDown.new_from_strings([text for _k, text in OWN_KINDS])
        kinds.update_property([Gtk.AccessibleProperty.LABEL], ["Task"])
        box.append(kinds)
        entry = FormulaEntry(predicate=True, operations=False, placeholder="∀x(Fx → Gx), Ga ∴ Fa")
        box.append(entry)
        size_row = Gtk.Box(spacing=8)
        size_label = label("UD size for an expansion:", wrap=False)
        size = Gtk.SpinButton.new_with_range(1, EXPANSION_MAX_UD, 1)
        size.set_value(2)
        size.update_property([Gtk.AccessibleProperty.LABEL], ["UD size for an expansion"])
        size_row.append(size_label)
        size_row.append(size)
        box.append(size_row)
        dialog = Adw.AlertDialog(
            heading="Your own sentences",
            body="An argument: premises separated by commas, then ∴ (or /) and the conclusion. A set: "
                 "sentences separated by commas (one sentence: make it true). Closed sentences only, at "
                 "most six; no operation symbols.")
        dialog.set_extra_child(box)
        dialog.add_response("cancel", "Cancel")
        dialog.add_response("ok", "Start")
        dialog.set_response_appearance("ok", Adw.ResponseAppearance.SUGGESTED)
        dialog.set_default_response("ok")
        dialog.set_close_response("cancel")

        def done(dlg, result):
            if dlg.choose_finish(result) == "ok":
                self.use_own(OWN_KINDS[kinds.get_selected()][0], entry.get_text(), int(size.get_value()))

        dialog.choose(self.win, None, done)

    def use_own(self, kind: str, text: str, ud: int = 2) -> bool:
        try:
            task = own_task(kind, text, ud)
        except ParseError as err:
            self.win.toast(f"Not usable: {err.message}")
            return False
        except ValueError as err:
            self.win.toast(f"Not usable: {err}")
            return False
        problem = {"group": OWN_GROUP, "kind": kind, "source": "own"}
        if kind == "invalid":
            problem.update(premises=[show(f) for f in task.premises], conclusion=show(task.conclusion))
        else:
            problem["sentences"] = [show(f) for f in task.premises]
        if kind == "expansion":
            problem["ud"] = ud
        problem["id"] = f"own-{kind}:{title(task)}" + (f" / {ud}" if kind == "expansion" else "")
        self.own = problem
        self.load(problem)
        return True

    def load(self, problem: dict, save_current: bool = True) -> None:
        if save_current and self.problem is not None:
            self.save()
        self.problem = problem
        self.task = task_of(problem)
        self.sig = signature(self.task.sentences)
        self.last_check = None
        self._save_error = ""
        clear(self.body)
        self.sync_chooser()
        source = problem.get("source")
        if source == "lecture":
            origin = f"From the lecturer's video “{problem.get('title', '')}”, as on the board."
        elif source == "app":
            origin = f"Written for this app (level {problem.get('level', 1)} of 3)."
            if self.task.kind != "expansion":
                origin += f" The app checked that a model with {self.task.ud} members exists."
        else:
            origin = "Your own sentences."
        self.body.append(label(origin, "dim-label", "caption"))
        foot = source_footer(self.win, problem) if problem.get("cite") else None
        if foot:
            self.body.append(foot)
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=4)
        for name, f in zip(self.task.labels(), self.task.sentences):
            box.append(label(f"{name}:   {show(f)}", "formula", selectable=True))
        self.body.append(card_box(box))
        self.body.append(label(describe_kind(self.task)))
        if source == "lecture" and self.task.kind != "expansion" and self.task.ud:
            self.body.append(label(f"The lecturer's own model has {self.task.ud} members.", "dim-label"))
        if self.task.kind == "expansion":
            self.build_expansion()
        else:
            self.build_model()
        self.feedback = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=6)
        self.body.append(self.feedback)
        self.reveal = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=6)
        self.body.append(self.reveal)

    # ------------------------------------------------------------------ model tasks
    def build_model(self) -> None:
        self.entries, self.statuses = [], []
        help_text = letters_help(self.sig)
        self.body.append(label("Your model" + (f" ({help_text})" if help_text else ""), "heading"))
        view = Gtk.TextView(monospace=True, wrap_mode=Gtk.WrapMode.WORD_CHAR, top_margin=8,
                            bottom_margin=8, left_margin=10, right_margin=10)
        view.add_css_class("formula")
        view.set_size_request(-1, 150)
        view.update_property([Gtk.AccessibleProperty.LABEL], ["Your model, one line per letter"])
        view.update_property([Gtk.AccessibleProperty.DESCRIPTION], [FORMAT_HELP])
        self.view = view
        self.buffer = view.get_buffer()
        saved = self.saved_rows()
        self._building = True
        try:
            self.buffer.set_text(saved[0][0] if saved else skeleton(self.sig))
        finally:
            self._building = False
        self.buffer.connect("changed", lambda *_: self.edited())
        frame = Gtk.Frame(child=view)
        self.body.append(frame)
        self.body.append(label(FORMAT_HELP, "dim-label", "caption"))
        buttons = Gtk.Box(spacing=8)
        for text, cb, css in (("Check my model", self.check, "suggested-action"),
                              ("Show one model", self.show_model, None),
                              ("Start again", self.reset, None)):
            buttons.append(self._button(text, cb, css))
        self.body.append(buttons)

    def model_text(self) -> str:
        start, end = self.buffer.get_bounds()
        return self.buffer.get_text(start, end, False)

    def set_model_text(self, text: str) -> None:
        self.buffer.set_text(text)

    def check(self) -> None:
        self.save()
        clear(self.feedback)
        try:
            model = parse_model_text(self.model_text(), self.sig)
        except ModelTextError as err:
            self.last_check = ("malformed", err.problems)
            self.verdict("The model cannot be read yet:", good=False)
            for p in err.problems:
                self.feedback.append(label(f"•  {p}"))
            return
        try:
            result = check_model(self.task, model)
        except CheckTooLarge as err:              # not graded: nothing is recorded
            self.last_check = ("too_big", str(err))
            self.verdict(str(err), good=False)
            return
        self.last_check = ("checked", result)
        self.verdict(result.verdict, good=result.ok)
        for line in result.lines:
            self.feedback.append(label(line.text(), selectable=True))
        if not result.ok:
            self.feedback.append(label(existence_hint(self.known()), "dim-label"))
        self.record("models", result.ok)

    def known(self) -> Existence:
        pid = self.problem["id"]
        if pid not in self.existence:
            self.existence[pid] = find_model(self.task)
        return self.existence[pid]

    def show_model(self) -> None:
        clear(self.reveal)
        known = self.known()
        if known.status != "found":
            self.reveal.append(card_box(label(known.message, wrap=True)))
            self.announce(known.message)
            return
        heading = label("The app's model (found by its own search, not the lecturer's):", "heading")
        text, too_big = editor_text(known.model, self.sig)
        extra = [label(too_big, "dim-label")] if too_big else []
        self.reveal.append(card_box(heading, label(text, "formula", selectable=True), *extra))
        self.announce("The app's model: " + text.replace("\n", "; "))

    # ------------------------------------------------------------------ expansion tasks
    def build_expansion(self) -> None:
        self.buffer = None
        self.entries, self.statuses = [], []
        saved = self.saved_rows()
        members = ", ".join(str(d) for d in range(self.task.ud))
        self._building = True
        try:
            for n, f in enumerate(self.task.sentences, 1):
                self.body.append(label(f"Expansion of sentence {n}, {show(f)}, over UD: {{{members}}}",
                                       "heading"))
                entry = FormulaEntry(placeholder="(F0 → G0) ∧ (F1 → G1)")
                name = f"Expansion of sentence {n} over UD {{{members}}}"
                entry.entry.update_property([Gtk.AccessibleProperty.LABEL], [name])
                if saved and n - 1 < len(saved):
                    entry.set_text(saved[n - 1][0])
                entry.entry.connect("changed", lambda *_: self.edited())
                status = label("", wrap=True, selectable=True)
                status.set_visible(False)
                self.body.append(entry)
                self.body.append(status)
                self.entries.append(entry)
                self.statuses.append(status)
        finally:
            self._building = False
        self.body.append(label(EXPANSION_HELP, "dim-label", "caption"))
        buttons = Gtk.Box(spacing=8)
        for text, cb, css in (("Check", self.check_expansion, "suggested-action"),
                              ("Show the expansion", self.show_expansion, None),
                              ("Start again", self.reset, None)):
            buttons.append(self._button(text, cb, css))
        self.body.append(buttons)

    def check_expansion(self) -> None:
        self.save()
        clear(self.feedback)
        grades = []
        for n, (f, entry, status) in enumerate(zip(self.task.sentences, self.entries, self.statuses), 1):
            g = grade_expansion(f, self.task.ud, entry.get_text())
            grades.append(g)
            mark = {"correct": "✓", "wrong": "✗"}.get(g.verdict, "•")
            text = f"{mark}  Sentence {n}: {g.message}"
            status.set_label(text)
            status.set_visible(True)
            for css in ("verdict-good", "verdict-bad", "verdict-neutral"):
                status.remove_css_class(css)
            # 'too_big': the app could not grade the answer, which says nothing against it
            status.add_css_class({"correct": "verdict-good", "too_big": "verdict-neutral"}
                                 .get(g.verdict, "verdict-bad"))
            entry.entry.update_property([Gtk.AccessibleProperty.DESCRIPTION],
                                        [text.replace("✓", "correct").replace("✗", "wrong")
                                         .replace("•", "not graded")])
        self.last_check = ("expansion", grades)
        text, good = expansion_summary([g.verdict for g in grades])
        self.verdict(text, good=good)
        right, total = sum(g.verdict == "correct" for g in grades), len(grades)
        if all(g.verdict in ("correct", "wrong") for g in grades):
            self.record("expansion", right == total)

    def show_expansion(self) -> None:
        clear(self.reveal)
        parts = [label("The app's expansion (outside in, one quantifier at a time; the last line is the "
                       "expansion):", "heading")]
        spoken = []
        for n, f in enumerate(self.task.sentences, 1):
            steps = expansion_steps(f, self.task.ud)
            parts.append(label(f"Sentence {n}: {show(f)}", "dim-label"))
            for line in steps:
                parts.append(label(line, "formula", selectable=True))
            spoken.append(f"sentence {n}: {steps[-1]}")
        self.reveal.append(card_box(*parts))
        self.announce("The app's expansion. " + "; ".join(spoken))

    # ------------------------------------------------------------------ shared
    def _button(self, text: str, cb, css) -> Gtk.Button:
        btn = Gtk.Button(label=text)
        btn.add_css_class("pill")
        if css:
            btn.add_css_class(css)
        btn.connect("clicked", lambda _b: cb())
        return btn

    def verdict(self, text: str, good: bool | None) -> None:
        """`good` None: the app could not decide, so the text is shown without a right or wrong look."""
        lbl = label(text, {True: "verdict-good", False: "verdict-bad"}.get(good, "verdict-neutral"),
                    selectable=True)
        self.verdict_label = lbl
        self.feedback.append(lbl)
        self.announce(text)

    def announce(self, text: str) -> None:
        """Have a screen reader say the result (GTK 4.14 and later)."""
        if hasattr(self.body, "announce") and hasattr(Gtk, "AccessibleAnnouncementPriority"):
            try:
                self.body.announce(text, Gtk.AccessibleAnnouncementPriority.MEDIUM)
            except (TypeError, AttributeError):
                pass

    def record(self, kind: str, ok: bool) -> None:
        try:
            self.win.store.record_attempt(kind, self.problem["id"][:60], 9, ok)
        except sqlite3.Error:
            pass                                    # the tally is lost; the check itself stands

    def reset(self) -> None:
        self.write(self.draft_id(), "")
        self.load(self.problem, save_current=False)

    # ------------------------------------------------------------------ drafts
    def draft_id(self) -> str:
        return DRAFT_PREFIX + self.problem["id"]

    def saved_rows(self) -> list:
        text = self._unsaved.get(self.draft_id())
        return unpack(self.win.store.proof(self.draft_id()) if text is None else text)

    def rows(self) -> list[tuple[str, str]]:
        if self.task.kind == "expansion":
            return [(e.get_text(), "") for e in self.entries]
        return [(self.model_text(), "")]

    def edited(self) -> None:
        if self._building:
            return
        clear(self.feedback)
        self.last_check = None
        for status, entry in zip(self.statuses, self.entries):
            status.set_label("")
            status.set_visible(False)
            entry.entry.update_property([Gtk.AccessibleProperty.DESCRIPTION], [""])
        self.save()

    def write(self, pid: str, text: str) -> bool:
        try:
            self.win.store.save_proof(pid, text)
        except (ValueError, sqlite3.Error) as err:
            self._unsaved[pid] = text
            message = str(err) if isinstance(err, ValueError) else f"The draft could not be saved: {err}"
            if message != self._save_error:
                self._save_error = message
                self.win.toast(message)
            return False
        self._unsaved.pop(pid, None)
        return True

    def save(self) -> bool:
        if self.problem is None or (self.task.kind != "expansion" and self.buffer is None):
            return True
        ok = self.write(self.draft_id(), pack(self.rows()))
        for pid, text in list(self._unsaved.items()):
            if pid != self.draft_id():
                ok = self.write(pid, text) and ok
        if ok:
            self._save_error = ""
        return ok

    # ------------------------------------------------------------------ self-test (smoke.sh)
    def selftest(self) -> None:
        store = self.win.store
        for p in self.problems:                       # every problem opens
            self.load(p)
            assert self.task is not None and self.chooser_text(p)
        # an invalidity task worked to success (Logic 2010 demo, Inval 3.801)
        demo = next(p for p in self.problems if p["id"] == "mdl-aKO7Th4nYg4-1")
        self.load(demo)
        self.reset()
        self.set_model_text("UD: {0, 1}\nG: {0}\nH: {0}")
        self.check()
        kind, result = self.last_check
        assert kind == "checked" and result.ok, self.last_check
        assert self.verdict_label.get_label().startswith("Correct")
        assert (9, "models") in store.attempt_summary()
        # a wrong model: the feedback names the sentence that fails, in words, with the member
        self.set_model_text("UD: {0, 1}\nG: {0, 1}\nH: {0}")
        assert self.last_check is None                # an edit takes the old verdict away
        self.check()
        kind, result = self.last_check
        assert kind == "checked" and not result.ok
        texts = [c.get_label() for c in _children(self.feedback)]
        assert any(t.startswith("Premise 2 is false ✗ (it must be true)") and "x = 1" in t for t in texts), texts
        assert any("There is such a model" in t for t in texts), texts
        # a malformed model: every problem is listed, nothing is recorded
        before = store.attempt_summary()[(9, "models")]
        self.set_model_text("UD: {0, 1}\nG: {0, 2}\nH: {(0,1)}\nK: {0}")
        self.check()
        kind, problems = self.last_check
        assert kind == "malformed" and len(problems) == 3, problems
        assert any("2 is not a member of the UD {0, 1}" in p for p in problems)
        assert store.attempt_summary()[(9, "models")] == before
        # the draft is saved as typed and comes back
        other = self.problems[1]
        self.load(other)
        self.load(demo)
        assert self.model_text() == "UD: {0, 1}\nG: {0, 2}\nH: {(0,1)}\nK: {0}"
        # Show one model: labelled as the app's, and it does the job
        self.show_model()
        card = _children(self.reveal)[0].inner
        shown = [c.get_label() for c in _children(card)]
        assert self.existence[demo["id"]].status == "found"
        assert shown[0].startswith("The app's model"), shown
        assert check_model(self.task, parse_model_text(shown[1], self.sig)).ok
        self.reset()
        assert self.model_text().startswith("UD: {0, 1}")
        # an expansion, right and wrong (Lecture 6, example A)
        exp = next(p for p in self.problems if p["id"] == "mdl-RD8B0F7Muzc-A")
        self.load(exp)
        self.reset()
        self.entries[0].set_text("(M(00)∨M(10)) ∧ (M(01)∨M(11))")
        self.check_expansion()
        assert self.last_check[1][0].verdict == "correct"
        assert self.statuses[0].get_label().startswith("✓")
        self.entries[0].set_text("(M(00)∨M(01)) ∧ (M(10)∨M(11))")    # the quantifiers' order mixed up
        self.check_expansion()
        assert self.last_check[1][0].verdict == "wrong"
        assert self.statuses[0].get_label().startswith("✗  Sentence 1: Not equivalent")
        self.entries[0].set_text("∃yM(y0) ∧ ∃yM(y1)")                 # a quantifier left in
        self.check_expansion()
        assert "still has a quantifier" in self.statuses[0].get_label()
        self.show_expansion()
        card = _children(self.reveal)[0].inner
        shown = [c.get_label() for c in _children(card)]
        assert shown[0].startswith("The app's expansion") and "(M(00) ∨ M(10)) ∧ (M(01) ∨ M(11))" in shown, shown
        assert (9, "expansion") in store.attempt_summary()
        self.reset()
        # your own sentences: an argument the app decides is valid, then one it can only search
        assert not self.use_own("invalid", "∃xFx, ∃xGx")           # no ∴: refused
        assert not self.use_own("consistent", "∀xL(xy)")          # not closed: refused
        assert self.use_own("invalid", "∀x(Fx → Gx), Fa ∴ Ga")
        assert self.chooser.get_selected() == len(self.problems)
        self.check()                                              # the skeleton: a and nothing else
        assert self.last_check[0] == "malformed"
        self.set_model_text("UD: {0}\nF: {0}\nG: { }\na: 0")
        self.check()
        texts = [c.get_label() for c in _children(self.feedback)]
        assert any("This argument is valid" in t for t in texts), texts
        assert self.use_own("invalid", "∃y∀xL(xy) ∴ ∀x∃yL(xy)")
        self.show_model()
        assert self.existence[self.problem["id"]].status == "unknown"
        card = _children(self.reveal)[0].inner
        assert "not a proof" in _children(card)[0].get_label()
        assert self.use_own("expansion", "∀x∃yL(xy)", 2)
        self.entries[0].set_text("(L(00) ∨ L(01)) ∧ (L(10) ∨ L(11))")
        self.check_expansion()
        assert self.last_check[1][0].verdict == "correct"
        self.reset()
        # a check too big to finish: said so, nothing graded or recorded
        before = store.attempt_summary()[(9, "models")]
        assert self.use_own("consistent", "∀i∀j∀k∀l∀m∀n∀o∀p∀q∀r∀s(F(ijklmnopqrs)↔F(ijklmnopqrs))")
        self.set_model_text("UD: {0, 1, 2, 3}\nF: { }")
        self.check()
        assert self.last_check[0] == "too_big", self.last_check
        assert self.verdict_label.get_label().startswith("The app could not finish checking")
        assert store.attempt_summary()[(9, "models")] == before
        self.reset()
        # the app's model has more members than the box reads: the feedback and the reveal say so
        five = ", ".join("∃x(" + " ∧ ".join(("" if b == "1" else "∼") + p + "x" for p, b in zip("FGH", c)) + ")"
                         for c in ("000", "001", "010", "011", "100"))
        assert self.use_own("consistent", five)
        self.set_model_text("UD: {0}\nF: { }\nG: { }\nH: { }")
        self.check()
        texts = [c.get_label() for c in _children(self.feedback)]
        assert any(f"models of at most {MAX_UD}" in t for t in texts), texts
        assert not any("keep trying" in t for t in texts), texts
        self.show_model()
        card = _children(self.reveal)[0].inner
        assert any("cannot be typed" in c.get_label() for c in _children(card))
        self.reset()
        self.load(self.problems[0])
        assert self.chooser.get_selected() == 0


def _children(box: Gtk.Widget) -> list:
    out, child = [], box.get_first_child()
    while child is not None:
        out.append(child)
        child = child.get_next_sibling()
    return out


def _label_factory(ellipsize: bool) -> Gtk.SignalListItemFactory:
    """Rows of the problem chooser. Problem titles are long sentences, so the chooser's button shortens
    them with … (the open list shows them whole) and the page never grows wider than the window."""
    from gi.repository import Pango
    factory = Gtk.SignalListItemFactory()

    def setup(_f, item):
        lbl = Gtk.Label(xalign=0)
        if ellipsize:
            lbl.set_ellipsize(Pango.EllipsizeMode.END)
            lbl.set_width_chars(20)
            lbl.set_max_width_chars(60)
        else:
            lbl.set_wrap(True)
            lbl.set_max_width_chars(80)
        item.set_child(lbl)

    def bind(_f, item):
        item.get_child().set_label(item.get_item().get_string())

    factory.connect("setup", setup)
    factory.connect("bind", bind)
    return factory
