"""The video tracker: every course video by unit, with watched ticks, notes and links."""

from __future__ import annotations

from .common import Adw, GLib, Gtk, copy_text, icon_button, open_video, scrolled_clamp
from .. import data
from ..store import MAX_NOTE, TextTooLong


class VideosPage(Gtk.Box):
    def __init__(self, app_window, only_unit: int | None = None):
        super().__init__(orientation=Gtk.Orientation.VERTICAL)
        self.win = app_window
        self.store = app_window.store
        self.videos = [v for v in app_window.videos if only_unit is None or v["unit"] == only_unit]
        self.only_unit = only_unit
        self.kind = None
        self.unit = None
        self.hide_watched = False
        self.stale = False

        if only_unit is None:
            bar = Gtk.Box(spacing=8, margin_top=8, margin_bottom=4, margin_start=12, margin_end=12)
            units = sorted({v["unit"] for v in self.videos})
            self.unit_values = [None] + units
            unit_dd = Gtk.DropDown.new_from_strings(["All units"] + [data.unit_title(u) for u in units])
            unit_dd.set_tooltip_text("Show one unit")
            unit_dd.connect("notify::selected", self._unit_changed)
            self.kind_values = [None, "lecture", "skill", "l2010", "example"]
            kind_dd = Gtk.DropDown.new_from_strings(
                ["All kinds", "Lectures", "Skills", "Logic 2010 demos", "Example problems"])
            kind_dd.set_tooltip_text("Show one kind of video")
            kind_dd.connect("notify::selected", self._kind_changed)
            hide = Gtk.CheckButton(label="Hide watched")
            hide.connect("toggled", self._hide_changed)
            for w in (unit_dd, kind_dd, hide):
                bar.append(w)
            self.append(bar)

        self.body = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=18)
        self.append(scrolled_clamp(self.body))
        self.refresh()

    # staleness: another page changed watched ticks or notes, so redraw when next shown
    def mark_stale(self) -> None:
        self.stale = True

    def on_show(self) -> None:
        if self.stale:
            self.refresh()

    # filters
    def _unit_changed(self, dd, _):
        self.unit = self.unit_values[dd.get_selected()]
        self.refresh()

    def _kind_changed(self, dd, _):
        self.kind = self.kind_values[dd.get_selected()]
        self.refresh()

    def _hide_changed(self, btn):
        self.hide_watched = btn.get_active()
        self.refresh()

    def refresh(self) -> None:
        self.stale = False
        child = self.body.get_first_child()
        while child:
            self.body.remove(child)
            child = self.body.get_first_child()
        state = self.store.videos()
        self.groups = {}
        shown = 0
        for unit in sorted({v["unit"] for v in self.videos}):
            if self.unit is not None and unit != self.unit:
                continue
            in_unit = [v for v in self.videos if v["unit"] == unit]
            rows = [v for v in in_unit
                    if (self.kind is None or v["kind"] == self.kind)
                    and not (self.hide_watched and state.get(v["id"], {}).get("watched"))]
            if not rows:
                continue
            group = Adw.PreferencesGroup(title=data.unit_title(unit))
            self.groups[unit] = (group, in_unit)
            for v in rows:
                group.add(self._row(v, state.get(v["id"], {})))
                shown += 1
            self.body.append(group)
        self._update_counts()
        if not shown:
            self.body.append(Adw.StatusPage(title="No videos match", icon_name="edit-find-symbolic",
                                            description="Change the filters above."))

    def _update_counts(self) -> None:
        state = self.store.videos()
        for unit, (group, in_unit) in self.groups.items():
            done = sum(1 for v in in_unit if state.get(v["id"], {}).get("watched"))
            group.set_description(f"{done} of {len(in_unit)} watched")

    def _row(self, v: dict, st: dict) -> Adw.ActionRow:
        kind = data.KIND_LABEL[v["kind"]]
        sub = v["label"] if v["label"] and v["label"] != kind else kind
        if v.get("uploaded"):
            sub += f" · {v['uploaded']}"
        row = Adw.ActionRow(title=v["title"], subtitle=sub, use_markup=False)
        check = Gtk.CheckButton(valign=Gtk.Align.CENTER, active=bool(st.get("watched")),
                                tooltip_text="Watched")
        check.update_property([Gtk.AccessibleProperty.LABEL], [f"Watched: {v['title']}"])
        check.video_id = v["id"]
        check.connect("toggled", self._toggled, v)
        row.add_prefix(check)
        note_btn = icon_button("document-edit-symbolic", "Your note on this video",
                               lambda: self._edit_note(v, note_btn))
        if st.get("note"):
            note_btn.add_css_class("accent")
        row.add_suffix(note_btn)
        row.add_suffix(icon_button("edit-copy-symbolic", "Copy the link",
                                   lambda: self._copy(v)))
        row.add_suffix(icon_button("media-playback-start-symbolic", "Open the video",
                                   lambda: self._open(v["id"])))
        if v.get("alt_id"):
            row.add_suffix(icon_button("media-playlist-repeat-symbolic",
                                       "Open the second upload of this lecture",
                                       lambda: self._open(v["alt_id"])))
        row.set_activatable_widget(check)
        return row

    def _toggled(self, check, v):
        self.store.set_watched(v["id"], check.get_active())
        self.win.state_changed(self)
        if self.hide_watched and check.get_active():
            # the row no longer belongs in the list; redraw once this signal has finished
            GLib.idle_add(self._redraw_once)
        else:
            self._update_counts()

    def _redraw_once(self) -> bool:
        self.refresh()
        return False

    def _copy(self, v):
        copy_text(data.video_url(v["id"]))
        self.win.toast("Link copied")

    def _open(self, video_id):
        open_video(self.win, video_id,
                   on_error=lambda msg: self.win.toast(f"Could not open the link: {msg}"))

    def _edit_note(self, v, button, text=None):
        """Ask for the note on video v. `text` starts the dialog with what the user had typed (after a
        failed save); otherwise it starts with the saved note."""
        buf = Gtk.TextBuffer(text=self.store.video(v["id"])["note"] if text is None else text)
        view = Gtk.TextView(buffer=buf, wrap_mode=Gtk.WrapMode.WORD_CHAR, top_margin=8,
                            bottom_margin=8, left_margin=8, right_margin=8)
        view.update_property([Gtk.AccessibleProperty.LABEL], ["Note"])
        frame = Gtk.Frame(child=Gtk.ScrolledWindow(child=view, min_content_height=180,
                                                   min_content_width=380))
        dialog = Adw.AlertDialog(heading=v["title"], body="Your note on this video")
        dialog.set_extra_child(frame)
        dialog.add_response("cancel", "Cancel")
        dialog.add_response("save", "Save")
        dialog.set_response_appearance("save", Adw.ResponseAppearance.SUGGESTED)
        dialog.set_default_response("save")
        dialog.set_close_response("cancel")

        def done(dlg, result):
            if dlg.choose_finish(result) != "save":
                return
            typed = buf.get_text(buf.get_start_iter(), buf.get_end_iter(), False)
            if not self._save_note(v, button, typed):
                self._edit_note(v, button, typed)        # keep what was typed, so nothing is lost

        dialog.choose(self.win, None, done)

    def _save_note(self, v, button, typed: str) -> bool:
        """Save the note; False (after a toast that says why) when the store refuses it."""
        text = typed.strip()
        try:
            self.store.set_note(v["id"], text)
        except TextTooLong as err:
            self.win.toast(str(err))
            return False
        self.win.state_changed(self)
        if text:
            button.add_css_class("accent")
        else:
            button.remove_css_class("accent")
        self.win.toast("Note saved")
        return True

    def selftest(self) -> None:
        """Tick one video through the real handler: other pages must be marked stale and, under
        'Hide watched', the row must leave this list."""
        v = self.videos[0]
        before = bool(self.store.video(v["id"])["watched"])
        today, unit_page = self.win.pages.get("today"), self.win.pages.get(f"unit{v['unit']}")
        if today is not None:
            today.stale = False
        if unit_page is not None:
            unit_page.videos_page.stale = False
        self.hide_watched = self.only_unit is None
        self.refresh()
        check = self._find_check(v["id"])
        assert check is not None, "the first video is not listed"
        check.set_active(not before)
        assert bool(self.store.video(v["id"])["watched"]) == (not before)
        if today is not None:
            assert today.stale, "Today was not marked stale"
        if unit_page is not None and unit_page.videos_page is not self:
            assert unit_page.videos_page.stale, "the unit's Videos tab was not marked stale"
        context = GLib.MainContext.default()
        while context.pending():
            context.iteration(False)
        if self.hide_watched and not before:
            assert self._find_check(v["id"]) is None, "a watched row is still listed"
        self.hide_watched = False
        self.store.set_watched(v["id"], before)
        self.refresh()
        assert self._find_check(v["id"]) is not None
        self._selftest_note(v)

    def _selftest_note(self, v) -> None:
        """A note over the limit is refused with a toast and the saved note stays; one at the limit
        is saved. (The dialog itself reopens with the typed text; it cannot be driven here.)"""
        old = self.store.video(v["id"])["note"]
        button, toasts = Gtk.Button(), []
        self.win.toast = toasts.append
        try:
            self.store.set_note(v["id"], "kept")
            assert not self._save_note(v, button, "x" * (MAX_NOTE + 1))
            assert len(toasts) == 1 and "20,000" in toasts[0] and "too long" in toasts[0], toasts
            assert self.store.video(v["id"])["note"] == "kept" and not button.has_css_class("accent")
            assert self._save_note(v, button, "  " + "y" * MAX_NOTE + "  ")   # spaces are trimmed first
            assert toasts[-1] == "Note saved" and button.has_css_class("accent")
            assert self.store.video(v["id"])["note"] == "y" * MAX_NOTE
        finally:
            del self.win.toast
            self.store.set_note(v["id"], old)

    def _find_check(self, vid: str):
        """The 'Watched' check button of a video's row, or None when the row is not listed."""
        stack, found = [self.body], None
        while stack:
            w = stack.pop()
            if isinstance(w, Gtk.CheckButton) and getattr(w, "video_id", None) == vid:
                found = w
            c = w.get_first_child()
            while c:
                stack.append(c)
                c = c.get_next_sibling()
        return found
