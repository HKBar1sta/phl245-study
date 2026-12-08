"""The start page: what to do next."""

from __future__ import annotations

from .common import Adw, Gtk, open_video, scrolled_clamp
from .. import data
from .. import store as stored


class TodayPage(Gtk.Box):
    def __init__(self, win):
        super().__init__(orientation=Gtk.Orientation.VERTICAL)
        self.win = win
        self.body = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=18)
        self.append(scrolled_clamp(self.body, 720))
        self.stale = True
        self.refreshed_on = None          # the local date when the page was last drawn

    def mark_stale(self):
        self.stale = True

    def on_show(self):
        if self.stale or stored.date_changed(self.refreshed_on):    # the due counts depend on the date
            self.refresh()

    def refresh(self):
        self.stale = False
        self.refreshed_on = stored.today()
        child = self.body.get_first_child()
        while child:
            self.body.remove(child)
            child = self.body.get_first_child()
        store, videos = self.win.store, self.win.videos
        state = store.videos()
        watched = sum(1 for v in videos if state.get(v["id"], {}).get("watched"))

        # next video
        group = Adw.PreferencesGroup(title="Next video",
                                     description=f"{watched} of {len(videos)} videos watched")
        nxt = next((v for v in videos if not state.get(v["id"], {}).get("watched")), None)
        if nxt:
            row = Adw.ActionRow(title=nxt["title"], use_markup=False,
                                subtitle=f"{data.unit_title(nxt['unit'])} · {data.KIND_LABEL[nxt['kind']]}")
            btn = Gtk.Button(label="Open", valign=Gtk.Align.CENTER)
            btn.add_css_class("suggested-action")
            btn.connect("clicked", lambda *_: open_video(
                self.win, nxt["id"],
                on_error=lambda msg: self.win.toast(f"Could not open the link: {msg}")))
            row.add_suffix(btn)
            done = Gtk.Button(label="Mark watched", valign=Gtk.Align.CENTER)
            done.connect("clicked", lambda *_: self._mark(nxt))
            row.add_suffix(done)
            group.add(row)
        else:
            group.add(Adw.ActionRow(title="Every video is marked as watched"))
        self.body.append(group)

        # flashcards due
        from .unit import card_counts
        cards = Adw.PreferencesGroup(title="Flashcards")
        any_unit = False
        for unit in range(1, 10):
            counts = card_counts(store, unit)
            if counts is None:
                continue
            any_unit = True
            due, new, total = counts
            row = Adw.ActionRow(title=data.unit_title(unit), use_markup=False,
                                subtitle=f"{due} due · {new} new · {total} cards", activatable=True)
            row.add_suffix(Gtk.Image(icon_name="go-next-symbolic"))
            row.connect("activated", lambda _r, unit=unit: self.win.show_page(f"unit{unit}"))
            cards.add(row)
        if not any_unit:
            cards.add(Adw.ActionRow(title="No unit content is installed yet"))
        self.body.append(cards)

    def _mark(self, v):
        self.win.store.set_watched(v["id"], True)
        self.win.state_changed(self)
        self.refresh()

    def selftest(self):
        """Back on a later day with nothing written: the page must redraw."""
        import datetime as dt
        self.refresh()
        self.stale = False
        self.on_show()
        assert self.refreshed_on == stored.today() and not self.stale
        first = self.body.get_first_child()
        self.on_show()
        assert self.body.get_first_child() is first, "an unchanged day must not redraw"
        self.refreshed_on = stored.today() - dt.timedelta(days=1)
        self.on_show()
        assert self.refreshed_on == stored.today()
        assert self.body.get_first_child() is not first, "a new day must redraw"
