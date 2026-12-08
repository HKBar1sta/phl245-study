"""The progress page: how much of each unit and each tool is done. The figures come from progress.py."""

from __future__ import annotations

from .common import Adw, Gtk, scrolled_clamp
from .. import data
from .. import progress
from .. import store as stored
from ..logic import modeltask


class ProgressPage(Gtk.Box):
    def __init__(self, win):
        super().__init__(orientation=Gtk.Orientation.VERTICAL)
        self.win = win
        self.body = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=18)
        self.append(scrolled_clamp(self.body, 720))
        self.stale = True
        self.refreshed_on = None          # the local date when the page was last drawn
        self.shown: dict | None = None

    def mark_stale(self):
        self.stale = True

    def on_show(self):
        # other pages save quiz, drill and tool attempts without announcing it, and the due counts
        # depend on the date, so the figures are read again every time the page is shown
        self.refresh()

    def summary(self) -> dict:
        from .derive import load_problems
        return progress.summary(self.win.store, self.win.videos, data.load_unit, load_problems(),
                                modeltask.load_problems())

    def refresh(self):
        self.stale = False
        self.refreshed_on = stored.today()
        child = self.body.get_first_child()
        while child:
            self.body.remove(child)
            child = self.body.get_first_child()
        s = self.shown = self.summary()

        overall = Adw.PreferencesGroup(title="Overall")
        overall.add(self._row("Videos watched", f"{s['videos']['watched']} of {s['videos']['total']}",
                              s["videos"]["watched"], s["videos"]["total"]))
        c = s["cards"]
        overall.add(self._row("Flashcards seen at least once",
                              f"{c['seen']} of {c['total']} · {c['due']} due today",
                              c["seen"], c["total"]))
        self.body.append(overall)

        units = Adw.PreferencesGroup(
            title="Units",
            description="A quiz question or drill counts as right once you have answered it correctly "
                        "at least once. The bar is the average of the unit's parts.")
        for row in s["units"]:
            unit = row["unit"]
            line = Adw.ActionRow(title=data.unit_title(unit), use_markup=False,
                                 subtitle=progress.unit_line(row), subtitle_lines=3,
                                 activatable=unit > 0)
            line.add_suffix(self._bar(progress.fraction(row), data.unit_title(unit)))
            if unit > 0:
                line.add_suffix(Gtk.Image(icon_name="go-next-symbolic"))
                line.connect("activated", lambda _r, unit=unit: self.win.show_page(f"unit{unit}"))
            units.add(line)
        self.body.append(units)

        tools = Adw.PreferencesGroup(
            title="Practice tools",
            description="A Derivations or Models problem counts as solved once one check of it has "
                        "succeeded; your own arguments and sentences there are not counted. The other "
                        "tools show every saved check, tables for your own arguments included.")
        for key, name, page in (("derivations", "Derivations", "tool-derive"),
                                ("models", "Models", "tool-models")):
            t = s[key]
            line = self._row(name, f"{t['right']} of {t['total']} solved · {t['tried']} tried",
                             t["right"], t["total"])
            line.set_activatable(True)
            line.add_suffix(Gtk.Image(icon_name="go-next-symbolic"))
            line.connect("activated", lambda _r, page=page: self.win.show_page(page))
            tools.add(line)
        for t in s["trainers"]:
            text = (f"{t['right']} right out of {t['answers']} saved checks" if t["answers"]
                    else "No checks saved yet")
            tools.add(Adw.ActionRow(title=t["name"], subtitle=text, use_markup=False))
        self.body.append(tools)

    def _bar(self, fraction: float, what: str) -> Gtk.ProgressBar:
        bar = Gtk.ProgressBar(fraction=max(0.0, min(1.0, fraction)), valign=Gtk.Align.CENTER,
                              width_request=90)
        bar.update_property([Gtk.AccessibleProperty.LABEL],
                            [f"{what}: {int(100 * fraction)} percent done"])   # rounded down: 100 only when done
        return bar

    def _row(self, title: str, text: str, done: int, total: int) -> Adw.ActionRow:
        row = Adw.ActionRow(title=title, subtitle=text, use_markup=False)
        row.add_suffix(self._bar(done / total if total else 0.0, title))
        return row

    def selftest(self) -> None:
        """The page must follow the store: one watched video and one right quiz answer more."""
        store, win = self.win.store, self.win
        self.refresh()
        before = self.shown
        assert before["videos"]["total"] == len(win.videos)
        assert before["derivations"]["total"] > 0 and before["models"]["total"] > 0
        unit_rows = {u["unit"]: u for u in before["units"]}
        assert all(n in unit_rows and unit_rows[n]["quiz"] for n in progress.UNITS)
        video = win.videos[0]
        was_watched = bool(store.video(video["id"])["watched"])
        question = data.load_unit(1)["quiz"][0]["id"]
        was_right = store.attempt_items().get(("quiz", question), (0, 0))[0] > 0
        store.set_watched(video["id"], not was_watched)
        store.record_attempt("quiz", question, 1, True)
        try:
            self.on_show()
            after = self.shown
            assert after["videos"]["watched"] == before["videos"]["watched"] + (-1 if was_watched else 1)
            quiz = lambda s: next(u for u in s["units"] if u["unit"] == 1)["quiz"]["right"]  # noqa: E731
            assert quiz(after) == quiz(before) + (0 if was_right else 1)
        finally:
            store.set_watched(video["id"], was_watched)
