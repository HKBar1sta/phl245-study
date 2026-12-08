"""The derivation page: write a derivation line by line and have each line checked (Units 4, 6 and 8).

The app never writes a line of the proof. It says whether each line follows, and why not.
"""

from __future__ import annotations

import json
import sqlite3
from importlib import resources

from .common import Adw, Gtk, card_box, clear, label, scrolled_clamp, source_footer
from .formula_entry import FormulaEntry
from ..drafts import pack, unpack
from ..logic import semantics as sem
from ..logic.derivation import Options, check
from ..logic.practice import parse_problem
from ..logic.syntax import ParseError, is_sentential, parse, show
from ..store import MAX_PROOF

# symbol, its name in words (for screen readers)
SYMBOLS = [("∼", "negation"), ("∧", "and"), ("∨", "or"), ("→", "arrow"), ("↔", "double arrow"),
           ("∀", "universal quantifier"), ("∃", "existential quantifier"), ("Show ", "the word Show")]
QUANTIFIER_SYMBOLS = ("∀", "∃")          # shown only on predicate-logic problems (Units 6 and 8)
HELP = ("One step per line. A show line is “Show” and a sentence, with no justification. Every other "
        "line has a sentence and a justification: the lines used, then the rule (2 pr1 mp). "
        "Assumptions: ass cd, ass id. Close a show with dd, cd or id at the end of a line "
        "(6 7 adj cd), or on a line with no sentence (4 5 id). Keyboard forms: "
        "~  &  |  ->  <->.")
HELP_QUANTIFIERS = ("Quantifiers (Units 6 and 8): ui, eg, ei, and qn, av with all rules; the term may be "
                    "named after a slash (pr1 ui/a, 2 ui/b(i)); ei stands alone on its line and needs a "
                    "new variable; a ∀ show line closes with ud on a line of its own (6 ud) or at the end "
                    "of a line (8 eg dd works the same way). Keyboard forms: @ for ∀, $ for ∃.")
OWN_PREFIX = "Your own argument: "
ASSUMPTION_NAMES = {"ass id": "ass id (indirect derivation)", "ass cd": "ass cd (conditional derivation)"}


def load_problems() -> list[dict]:
    text = resources.files("phl245.content").joinpath("derivations.json").read_text(encoding="utf-8")
    return json.loads(text)["problems"]


def problem_title(p: dict) -> str:
    left = ",  ".join(show(parse(x)) for x in p["premises"])
    return (left + "   ∴   " if left else "∴   ") + show(parse(p["conclusion"]))


def problem_options(p: dict) -> Options:
    no = p.get("no", [])
    return Options(rules=p["rules"], allow_ass_id="ass id" not in no, allow_ass_cd="ass cd" not in no)


def row_status(res, report) -> tuple[str, bool]:
    """The visible (and spoken) status of one checked line, and whether it is correct."""
    if not res.ok:
        return f"✗  {res.message}", False
    bits = ["✓"]
    if res.kind == "show":
        bits.append("show cancelled" if res.number in report.cancelled else "show line still open")
    if res.closes:
        bits.append(f"closes the show on line {res.closes}")
    if res.number in report.boxed:
        bits.append("inside a closed box, no longer available")
    elif res.kind == "line" and res.formula is not None:
        bits.append("available")
    if res.note:
        bits.append(res.note)
    return "  ".join(bits), True


class DerivationPage(Gtk.Box):
    def __init__(self, win):
        super().__init__(orientation=Gtk.Orientation.VERTICAL)
        self.win = win
        self.problems = load_problems()
        self.own: dict | None = None
        self.problem: dict | None = None
        self.rows: list[tuple[Gtk.Entry, Gtk.Entry, Gtk.Label]] = []
        self._widgets: dict = {}
        self._building = False          # True while rows are being put in: no saving, no clearing
        self._syncing = False           # True while the chooser is set from code
        self._save_error = ""
        self._unsaved: dict[str, str] = {}           # problem id -> draft text the store has not accepted
        self.report = None
        self.descriptions: dict[int, str] = {}       # row number -> accessible description given
        bar = Gtk.Box(spacing=8, margin_top=8, margin_bottom=4, margin_start=12, margin_end=12)
        names = [f"{p['group']}: {problem_title(p)}" for p in self.problems]
        self.chooser = Gtk.DropDown.new_from_strings(names)
        self.chooser.set_tooltip_text("Problem")
        self.chooser.update_property([Gtk.AccessibleProperty.LABEL], ["Problem"])
        self.chooser.set_hexpand(True)
        self.chooser.connect("notify::selected", lambda *_: self.chosen())
        bar.append(self.chooser)
        own = Gtk.Button(label="Your own argument…")
        own.connect("clicked", lambda *_: self.ask_own())
        bar.append(own)
        self.append(bar)
        self.body = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=10)
        self.append(scrolled_clamp(self.body, 900))
        self.focused: Gtk.Entry | None = None
        self.load(self.problems[0])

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
        """Make the chooser show the problem that is open (the custom one has its own last item)."""
        model = self.chooser.get_model()
        count = len(self.problems)
        if self.problem is self.own and self.own is not None:
            text = OWN_PREFIX + problem_title(self.own)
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
        entry = FormulaEntry(placeholder="P → Q, Q → R ∴ P → R")
        dialog = Adw.AlertDialog(
            heading="Your own argument",
            body="Premises separated by commas, then ∴ (or /) and the conclusion. With no premises, "
                 "type only the sentence to prove. The app checks first that the argument is valid.")
        dialog.set_extra_child(entry)
        dialog.add_response("cancel", "Cancel")
        dialog.add_response("ok", "Start")
        dialog.set_response_appearance("ok", Adw.ResponseAppearance.SUGGESTED)
        dialog.set_default_response("ok")
        dialog.set_close_response("cancel")

        def done(dlg, result):
            if dlg.choose_finish(result) == "ok":
                self.use_own(entry.get_text())

        dialog.choose(self.win, None, done)

    def use_own(self, text: str) -> bool:
        try:
            kind, formulas, conclusion = parse_problem(text)
            if kind == "set":
                raise ParseError("put ∴ before the conclusion")
            if kind == "sentence":
                formulas, conclusion = [], formulas[0]
            if len(sem.letters_of(formulas + [conclusion])) > 8:
                raise ParseError("use at most eight sentence letters")
            valid = sem.is_valid(formulas, conclusion)
        except ParseError as err:
            self.win.toast(f"Not usable: {err.message}")
            return False
        except ValueError:
            self.win.toast("Only sentence letters and connectives are checked so far")
            return False
        if not valid:
            self.win.toast("That argument is invalid, so it has no derivation")
            return False
        self.own = {"id": "own:" + ", ".join(show(f) for f in formulas) + " / " + show(conclusion),
                    "premises": [show(f) for f in formulas], "conclusion": show(conclusion),
                    "rules": "all", "source": "own", "group": "Your own argument"}
        self.load(self.own)
        return True

    def load(self, problem: dict, save_current: bool = True) -> None:
        if save_current and self.problem is not None and self.rows:
            self.save()                                  # the outgoing problem keeps its draft
        self.problem = problem
        self.premises = [parse(p) for p in problem["premises"]]
        self.conclusion = parse(problem["conclusion"])
        self.focused = None
        self._widgets = {}
        self.rows = []
        self.report = None
        self.descriptions = {}
        self._save_error = ""
        clear(self.body)
        self.sync_chooser()
        if problem["source"] == "app":
            origin = "Written for this app; the argument was checked to be valid by truth table."
        elif problem["source"] == "lecture":
            origin = f"The argument from the lecturer's video “{problem.get('title', '')}”."
        else:
            origin = "Your own argument (valid by truth table)."
        self.body.append(label(origin, "dim-label", "caption"))
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=4)
        for n, f in enumerate(self.premises, 1):
            box.append(label(f"pr{n}   {show(f)}", "formula", selectable=True))
        box.append(label(f"∴   {show(self.conclusion)}", "formula", selectable=True))
        self.body.append(card_box(box))
        predicate = not all(is_sentential(f) for f in self.premises + [self.conclusion])
        if predicate:
            rules = ("the basic rules only: the ten sentential basic rules and ui, eg, ei, ud"
                     if problem["rules"] == "basic" else
                     "all rules: the basic rules (with ui, eg, ei, ud) and nc, nb, dm, sc, cdj, qn, av")
        else:
            rules = ("the ten basic rules only" if problem["rules"] == "basic"
                     else "all rules: the ten basic rules and nc, nb, dm, sc, cdj")
        allowed = f"Allowed here: {rules}."
        no = [ASSUMPTION_NAMES.get(x, x) for x in problem.get("no", [])]
        if no:
            allowed += " This problem does not allow " + " or ".join(no) + "."
        self.allowed = label(allowed, "dim-label")
        self.body.append(self.allowed)
        foot = source_footer(self.win, problem) if problem.get("cite") else None
        if foot:
            self.body.append(foot)
        palette = Gtk.Box(spacing=4)
        self.symbol_buttons = []
        for sym, name in SYMBOLS:
            if sym in QUANTIFIER_SYMBOLS and not predicate:
                continue
            btn = Gtk.Button(label=sym.strip())
            btn.set_tooltip_text(f"Insert {sym.strip()} ({name}) into the sentence being typed")
            btn.update_property([Gtk.AccessibleProperty.LABEL], [f"Insert {name}"])
            btn.set_focus_on_click(False)
            btn.connect("clicked", lambda _b, s=sym: self.insert(s))
            palette.append(btn)
            self.symbol_buttons.append((btn, name))
        self.body.append(palette)
        self.grid = Gtk.Grid(column_spacing=8, row_spacing=4)
        self.body.append(self.grid)
        text = self._unsaved.get(problem["id"])
        saved = unpack(self.win.store.proof(problem["id"]) if text is None else text)
        self._building = True
        try:
            for f, j in saved or [("Show " + show(self.conclusion), "")]:
                self.add_row(f, j)
        finally:
            self._building = False
        buttons = Gtk.Box(spacing=8)
        for text, cb, css in (("Check", self.check, "suggested-action"), ("Add a line", self.add_row, None),
                              ("Remove last line", self.remove_row, None), ("Start again", self.reset, None)):
            btn = Gtk.Button(label=text)
            btn.add_css_class("pill")
            if css:
                btn.add_css_class(css)
            btn.connect("clicked", lambda _b, cb=cb: cb())
            buttons.append(btn)
        self.body.append(buttons)
        self.verdict = label("", wrap=True)
        self.body.append(self.verdict)
        self.body.append(label(HELP, "dim-label", "caption"))
        if predicate:
            self.body.append(label(HELP_QUANTIFIERS, "dim-label", "caption"))

    # ------------------------------------------------------------------ the draft
    def write(self, pid: str, text: str) -> bool:
        """Give the store a draft. If it refuses (too long, or a database error) the draft stays in
        `_unsaved` and every later save tries again; the page says so once per kind of error."""
        try:
            self.win.store.save_proof(pid, text)
        except (ValueError, sqlite3.Error) as err:
            self._unsaved[pid] = text
            message = str(err) if isinstance(err, ValueError) else f"The draft could not be saved: {err}"
            if message != self._save_error:              # say it once, not on every key
                self._save_error = message
                self.win.toast(message)
            return False
        self._unsaved.pop(pid, None)
        return True

    def save(self) -> bool:
        ok = self.write(self.problem["id"], pack(self.rows_as_typed()))
        for pid, text in list(self._unsaved.items()):    # earlier drafts the store refused
            if pid != self.problem["id"]:
                ok = self.write(pid, text) and ok
        if ok:
            self._save_error = ""
        return ok

    def edited(self) -> None:
        """The text or the rows changed: take away the feedback that no longer holds, then save the
        draft (a failed save keeps the text in the editor and is tried again on the next change)."""
        if self._building:
            return
        self.invalidate()
        self.save()

    def invalidate(self) -> None:
        """Forget the last check: its verdict, and on every row its status, spoken description and
        indent (a closing line changes the status of the lines above it)."""
        self.report = None
        self.verdict.set_label("")
        self.verdict.remove_css_class("verdict-good")
        self.verdict.remove_css_class("verdict-bad")
        for index, (fe, je, status) in enumerate(self.rows):
            status.set_label("")
            status.set_visible(False)
            fe.set_margin_start(0)
            self.describe(index + 1, fe, je, "")

    def describe(self, number: int, fe: Gtk.Entry, je: Gtk.Entry, text: str) -> None:
        self.descriptions[number] = text
        for entry in (fe, je):
            entry.update_property([Gtk.AccessibleProperty.DESCRIPTION], [text])

    # ------------------------------------------------------------------ the editor
    def insert(self, sym: str) -> None:
        current = [fe for fe, _je, _s in self.rows]
        entry = self.focused if self.focused in current else (current[-1] if current else None)
        if entry is None:
            return
        pos = entry.get_position()
        entry.insert_text(sym, pos)
        entry.grab_focus()
        entry.set_position(pos + len(sym))

    def add_row(self, formula: str = "", just: str = "") -> None:
        n = len(self.rows) + 1
        num = label(f"{n}.", "dim-label", wrap=False)
        fe = Gtk.Entry(text=formula, hexpand=True, placeholder_text="Show … or a sentence")
        fe.add_css_class("formula")
        fe.update_property([Gtk.AccessibleProperty.LABEL], [f"Line {n}, sentence"])
        je = Gtk.Entry(text=just, width_chars=16, placeholder_text="justification")
        je.update_property([Gtk.AccessibleProperty.LABEL], [f"Line {n}, justification"])
        focus = Gtk.EventControllerFocus()
        focus.connect("enter", lambda *_a, e=fe: setattr(self, "focused", e))
        fe.add_controller(focus)
        fe.connect("activate", lambda *_: je.grab_focus())
        je.connect("activate", lambda *_a, n=n: self.next_row(n))
        fe.connect("changed", lambda *_a: self.edited())
        je.connect("changed", lambda *_a: self.edited())
        status = label("", wrap=True)
        self.grid.attach(num, 0, 2 * n, 1, 1)
        self.grid.attach(fe, 1, 2 * n, 1, 1)
        self.grid.attach(je, 2, 2 * n, 1, 1)
        self.grid.attach(status, 1, 2 * n + 1, 2, 1)
        status.set_visible(False)
        self.rows.append((fe, je, status))
        self._widgets[n] = (num, fe, je, status)
        self.edited()

    def next_row(self, n: int) -> None:
        if n == len(self.rows):
            self.add_row()
        self.rows[n][0].grab_focus()

    def remove_row(self) -> None:
        if len(self.rows) <= 1:
            return
        n = len(self.rows)
        for w in self._widgets.pop(n):
            self.grid.remove(w)
        fe, _je, _s = self.rows.pop()
        if self.focused is fe:
            self.focused = None
        self.descriptions.pop(n, None)
        self.edited()

    def reset(self) -> None:
        self.write(self.problem["id"], "")
        self.load(self.problem, save_current=False)

    def rows_as_typed(self) -> list[tuple[str, str]]:
        """What is in the editor, exactly as typed (blank rows and spaces included): the saved draft."""
        return [(fe.get_text(), je.get_text()) for fe, je, _s in self.rows]

    def lines(self) -> list[tuple[str, str]]:
        """The rows for the checker: trimmed, and without blank rows at the end (one is kept)."""
        rows = [(f.strip(), j.strip()) for f, j in self.rows_as_typed()]
        while len(rows) > 1 and rows[-1] == ("", ""):
            rows.pop()
        return rows

    def check(self) -> None:
        rows = self.lines()
        self.save()
        report = check(self.premises, self.conclusion, rows, problem_options(self.problem))
        self.report = report
        for index, ((fe, je, status), res) in enumerate(zip(self.rows, report.lines)):
            fe.set_margin_start(18 * res.depth)
            text, good = row_status(res, report)
            status.set_label(text)
            status.remove_css_class("verdict-good")
            status.remove_css_class("verdict-bad")
            status.add_css_class("verdict-good" if good else "verdict-bad")
            status.set_visible(True)
            self.describe(index + 1, fe, je, text.replace("✓", "correct").replace("✗", "wrong"))
        for index, (fe, je, status) in enumerate(self.rows[len(report.lines):], len(report.lines)):
            status.set_visible(False)
            self.describe(index + 1, fe, je, "")
        self.verdict.set_label(report.message)
        self.verdict.remove_css_class("verdict-good")
        self.verdict.remove_css_class("verdict-bad")
        if report.complete:
            self.verdict.add_css_class("verdict-good")
        elif not report.ok:
            self.verdict.add_css_class("verdict-bad")
        self.announce(report.message)
        if report.complete or not report.ok:
            try:
                self.win.store.record_attempt("derivation", self.problem["id"][:60],
                                              self.problem.get("unit", 4), report.complete)
            except sqlite3.Error:
                pass                                       # the tally is lost; the check itself stands

    def announce(self, text: str) -> None:
        """Have a screen reader say the verdict (GTK 4.14 and later)."""
        if hasattr(self.verdict, "announce") and hasattr(Gtk, "AccessibleAnnouncementPriority"):
            try:
                self.verdict.announce(text, Gtk.AccessibleAnnouncementPriority.MEDIUM)
            except (TypeError, AttributeError):
                pass

    # ------------------------------------------------------------------ self-test (smoke.sh)
    def selftest(self) -> None:
        store = self.win.store
        assert len(self.problems) >= 15
        for p in self.problems:
            self.load(p)
            self.check()
            assert not self.report.complete and self.report.ok, p["id"]
            assert self.chooser.get_selected() == self.problems.index(p)
        first, second = self.problems[0], self.problems[1]   # P → Q, P ∴ Q   and   P → Q, ∼Q ∴ ∼P
        self.load(first)
        self.reset()
        self.rows[0][0].set_text("Show Q")
        self.add_row("Q", "pr1 pr2 mt dd")
        self.check()
        assert not self.report.ok and self.rows[1][2].get_label().startswith("✗")
        assert "wrong" in self.descriptions[2]
        self.rows[1][1].set_text("pr1 pr2 mp dd")
        assert self.verdict.get_label() == "" and not self.rows[1][2].get_visible()      # item 10
        self.check()
        assert self.report.complete, self.report.message
        assert "closes the show on line 1" in self.rows[1][2].get_label()
        assert "inside a closed box" in self.rows[1][2].get_label()                     # item 14
        assert "inside a closed box" in self.descriptions[2]
        assert "show cancelled" in self.descriptions[1]
        assert all(name in ("negation", "and", "or", "arrow", "double arrow", "universal quantifier",
                            "existential quantifier", "the word Show")
                   for _b, name in self.symbol_buttons)
        assert [b.get_label() for b, _n in self.symbol_buttons] == ["∼", "∧", "∨", "→", "↔", "Show"]
        assert unpack(store.proof(first["id"])) == [("Show Q", ""), ("Q", "pr1 pr2 mp dd")]
        # item 10: an edit or a row change takes the verdict away
        self.rows[1][1].set_text("pr1 pr2 mt dd")
        assert self.verdict.get_label() == "" and self.report is None
        self.rows[1][1].set_text("pr1 pr2 mp dd")
        self.check()
        assert self.report.complete
        self.remove_row()
        assert self.verdict.get_label() == ""
        self.add_row("Q", "pr1 pr2 mp dd")
        # item 9: unchecked work is kept when switching problems, and so is a removed row
        self.add_row("P", "pr2")
        self.load(second)
        self.load(first)
        assert [fe.get_text() for fe, _j, _s in self.rows] == ["Show Q", "Q", "P"], self.lines()
        self.remove_row()
        self.chooser.set_selected(1)
        assert self.problem is second
        self.chooser.set_selected(0)
        assert self.problem is first and len(self.rows) == 2
        # item 11: tabs and newlines inside a field survive saving
        self.rows[1][0].set_text("P\t→Q")
        self.rows[1][1].set_text("pr1\npr2")
        want = (self.rows[1][0].get_text(), self.rows[1][1].get_text())
        assert "\t" in want[0] and "\n" in want[1], want
        self.load(second)
        self.load(first)
        assert len(self.rows) == 2 and (self.rows[1][0].get_text(), self.rows[1][1].get_text()) == want
        assert unpack("Show Q\t\nQ\tpr1 pr2 mp dd") == [("Show Q", ""), ("Q", "pr1 pr2 mp dd")]
        assert unpack("[P]\tpr1") == [("[P]", "pr1")]
        assert unpack(pack([("a\tb", "c\nd")])) == [("a\tb", "c\nd")]
        self.rows[1][0].set_text("Q")
        self.rows[1][1].set_text("pr1 pr2 mp dd")
        # item 12: the palette never writes into a row that is no longer on the page
        old = self.rows[1][0]
        self.focused = old
        self.load(second)
        assert self.focused is None
        before = self.rows[-1][0].get_text()
        self.insert("∼")
        after = self.rows[-1][0].get_text()
        assert old.get_text() == "Q" and len(after) == len(before) + 1 and "∼" in after
        self.reset()
        self.load(first)
        assert self.rows[1][1].get_text() == "pr1 pr2 mp dd"                            # saved work comes back
        self.reset()
        assert len(self.rows) == 1 and store.proof(first["id"]) == ""
        # item 5: a problem's own restriction is shown and applied
        restricted = next(p for p in self.problems if "ass id" in p.get("no", []))
        self.load(restricted)
        assert "does not allow ass id" in self.allowed.get_label()
        self.reset()
        for f, j in [("R", "aid"), ("Q", "pr1 pr3 mp"), ("∼Q", "2 pr2 mp 3 id")]:
            self.add_row(f, j)
        self.check()
        assert not self.report.complete and "does not allow" in self.rows[1][2].get_label()
        self.reset()
        # item 13: the chooser shows the custom argument while it is open
        self.load(first)
        assert not self.use_own("P ∴ Q")                  # invalid: refused
        assert not self.use_own("P ∧")
        assert self.use_own("P → Q, Q → R ∴ P → R") and self.problem["source"] == "own"
        index = self.chooser.get_selected()
        assert index == len(self.problems)
        assert self.chooser.get_model().get_string(index).startswith(OWN_PREFIX)
        self.chooser.set_selected(0)
        assert self.problem is first
        self.chooser.set_selected(len(self.problems))
        assert self.problem["source"] == "own"
        assert self.use_own("P → P") and not self.premises
        assert self.chooser.get_model().get_n_items() == len(self.problems) + 1
        assert self.chooser.get_model().get_string(len(self.problems)).endswith("P → P")
        self.load(first)
        assert self.chooser.get_selected() == 0
        # E3: the draft is saved as typed (spaces and blank rows included); only the checker gets a trimmed copy
        self.reset()
        self.rows[0][0].set_text("  Show Q  ")
        self.add_row()
        self.add_row()
        self.load(second)
        self.load(first)
        assert self.rows_as_typed() == [("  Show Q  ", ""), ("", ""), ("", "")], self.rows_as_typed()
        assert unpack(store.proof(first["id"])) == [("  Show Q  ", ""), ("", ""), ("", "")]
        self.check()
        assert self.report.ok and not self.report.complete and len(self.report.lines) == 1
        assert self.rows_as_typed()[0] == ("  Show Q  ", "")
        # E1: a change takes every row's status, spoken description and indent away, not only the later rows
        self.reset()
        self.rows[0][0].set_text("Show Q")
        self.add_row("Q", "pr1 pr2 mp dd")
        self.check()
        assert self.report.complete and "show cancelled" in self.rows[0][2].get_label()
        assert self.rows[1][0].get_margin_start() == 18 and self.descriptions[1]

        def cleared():
            assert self.report is None and self.verdict.get_label() == ""
            for n, (fe, _je, status) in enumerate(self.rows, 1):
                assert status.get_label() == "" and not status.get_visible(), n
                assert self.descriptions[n] == "" and fe.get_margin_start() == 0, n

        self.rows[1][1].set_text("pr1 pr2 mt dd")
        cleared()
        self.rows[1][1].set_text("pr1 pr2 mp dd")
        self.check()
        assert self.report.complete
        self.remove_row()
        cleared()
        # E2: a failed save (database error, or text over the limit) neither raises nor leaves the old
        # verdict standing; the text stays in the editor and is saved at the next change
        self.add_row("Q", "pr1 pr2 mp dd")
        self.check()
        assert self.report.complete and not self._unsaved
        store.db.execute("PRAGMA query_only = ON")
        try:
            self.rows[1][1].set_text("pr1 pr2 mt dd")
            cleared()
            assert self.rows[1][1].get_text() == "pr1 pr2 mt dd" and first["id"] in self._unsaved
            self.check()                                   # a check with a failing store does not raise either
            assert not self.report.ok
            self.load(second)
            self.load(first)
            assert self.rows[1][1].get_text() == "pr1 pr2 mt dd"      # the unsaved draft came back
        finally:
            store.db.execute("PRAGMA query_only = OFF")
        self.rows[1][1].set_text("pr1 pr2 mp dd")
        assert not self._unsaved
        assert unpack(store.proof(first["id"])) == [("Show Q", ""), ("Q", "pr1 pr2 mp dd")]
        self.rows[1][1].set_text("x" * (MAX_PROOF + 1))
        assert first["id"] in self._unsaved and len(self.rows[1][1].get_text()) == MAX_PROOF + 1
        assert len(store.proof(first["id"])) < 1000                  # the oversize text was refused
        self.rows[1][1].set_text("pr1 pr2 mp dd")
        assert not self._unsaved
        self.reset()
        # Units 6 and 8: a predicate problem completes with ui and ud, and ei to a used variable is refused
        quant = next(p for p in self.problems if p["id"] == "dv-OROAXl9ND00-2")   # ∀x(Fx ↔ P), ∃xFx ∴ ∀xFx
        self.load(quant)
        assert "ui, eg, ei, ud" in self.allowed.get_label()
        assert [b.get_label() for b, _n in self.symbol_buttons] == ["∼", "∧", "∨", "→", "↔", "∀", "∃", "Show"]
        self.reset()
        self.add_row("Show Fx", "")
        self.add_row("Fx", "pr2 ei")
        self.check()
        assert not self.report.complete
        assert "x is not a new variable" in self.rows[2][2].get_label(), self.rows[2][2].get_label()
        self.reset()
        for f, j in [("Show Fx", ""), ("Fi", "pr2 ei/i"), ("Fx ↔ P", "pr1 ui"), ("Fi ↔ P", "pr1 ui/i"),
                     ("P → Fx", "4 bc"), ("Fi → P", "5 bc"), ("P", "3 7 mp"), ("Fx", "6 8 mp"), ("", "9 dd"),
                     ("", "2 ud")]:
            self.add_row(f, j)
        self.check()
        assert self.report.complete, self.report.message
        assert "closes the show on line 1" in self.rows[10][2].get_label()
        assert (6, "derivation") in store.attempt_summary()                   # counted under Unit 6
        self.reset()
        self.load(first)
        assert self.chooser.get_selected() == 0
