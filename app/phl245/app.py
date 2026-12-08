"""PHL245 Study: application and main window."""

from __future__ import annotations

import os
import sys

import gi

gi.require_version("Gtk", "4.0")
gi.require_version("Adw", "1")
from gi.repository import Adw, Gio, GLib, Gtk  # noqa: E402

from . import data  # noqa: E402
from .readlimit import TooLarge, read_limited  # noqa: E402
from .store import MAX_BACKUP_BYTES, ImportProblem, Store, backup_text, parse_backup  # noqa: E402
from .ui.common import install_css  # noqa: E402
from .ui.videos import VideosPage  # noqa: E402

APP_ID = "local.schoolapps.PHL245"
VERSION = "0.1"


class Window(Adw.ApplicationWindow):
    def __init__(self, app: "App"):
        super().__init__(application=app, title="PHL245 Study", default_width=1100, default_height=760)
        self.store = app.store
        self.videos = data.load_videos()
        self.video_index = {v["id"]: v for v in self.videos}
        for v in self.videos:
            if v.get("alt_id"):
                self.video_index[v["alt_id"]] = v
        self.pages: dict[str, Gtk.Widget] = {}
        self.factories: dict[str, tuple[str, callable]] = {}

        self.toasts = Adw.ToastOverlay()
        self.set_content(self.toasts)
        self.split = Adw.NavigationSplitView(min_sidebar_width=230, max_sidebar_width=300)
        self.toasts.set_child(self.split)

        # sidebar
        self.listbox = Gtk.ListBox(selection_mode=Gtk.SelectionMode.SINGLE)
        self.listbox.add_css_class("navigation-sidebar")
        self.listbox.connect("row-activated", self._row_activated)
        menu = Gio.Menu()
        menu.append("Export backup…", "app.export")
        menu.append("Import backup…", "app.import")
        menu.append("About PHL245 Study", "app.about")
        side_header = Adw.HeaderBar()
        side_header.pack_end(Gtk.MenuButton(icon_name="open-menu-symbolic", menu_model=menu,
                                            tooltip_text="Main menu", primary=True))
        side = Adw.ToolbarView(content=Gtk.ScrolledWindow(
            hscrollbar_policy=Gtk.PolicyType.NEVER, child=self.listbox))
        side.add_top_bar(side_header)
        self.split.set_sidebar(Adw.NavigationPage(title="PHL245 Study", child=side))

        # content
        self.stack = Gtk.Stack(transition_type=Gtk.StackTransitionType.CROSSFADE, vexpand=True)
        self.content_page = Adw.NavigationPage(title="Today")
        content = Adw.ToolbarView(content=self.stack)
        content.add_top_bar(Adw.HeaderBar())
        self.content_page.set_child(content)
        self.split.set_content(self.content_page)

        bp = Adw.Breakpoint.new(Adw.BreakpointCondition.parse("max-width: 720sp"))
        bp.add_setter(self.split, "collapsed", True)
        self.add_breakpoint(bp)

        self._build_sidebar()
        self.show_page("today")

    # ---------------------------------------------------------------- sidebar
    def _build_sidebar(self) -> None:
        from .ui.today import TodayPage
        self._add_entry("today", "Today", "go-home-symbolic", lambda: TodayPage(self))
        self._add_entry("videos", "Videos", "media-playback-start-symbolic", lambda: VideosPage(self))
        from .ui.progress import ProgressPage
        self._add_entry("progress", "Progress", "object-select-symbolic", lambda: ProgressPage(self))
        self._add_header("Units")
        from .ui.unit import UnitPage
        for unit in range(1, 10):
            self._add_entry(f"unit{unit}", f"{unit}  {data.UNIT_TOPIC.get(unit, '')}", None,
                            lambda unit=unit: UnitPage(self, unit), title=data.unit_title(unit))
        from .ui import tools
        entries = tools.entries(self)
        if entries:
            self._add_header("Practice tools")
            for key, title, icon, factory in entries:
                self._add_entry(key, title, icon, factory)

    def _add_header(self, text: str) -> None:
        lbl = Gtk.Label(label=text, xalign=0, margin_top=14, margin_bottom=4, margin_start=10)
        lbl.add_css_class("heading")
        lbl.add_css_class("dim-label")
        row = Gtk.ListBoxRow(child=lbl, activatable=False, selectable=False, focusable=False)
        self.listbox.append(row)

    def _add_entry(self, key, text, icon, factory, title=None) -> None:
        box = Gtk.Box(spacing=10, margin_top=6, margin_bottom=6, margin_start=4, margin_end=4)
        if icon:
            box.append(Gtk.Image(icon_name=icon))
        box.append(Gtk.Label(label=text, xalign=0, ellipsize=3))
        row = Gtk.ListBoxRow(child=box)
        row.page_key = key
        self.listbox.append(row)
        self.factories[key] = (title or text, factory)

    def _row_activated(self, _box, row) -> None:
        self.show_page(row.page_key)
        self.split.set_show_content(True)

    def show_page(self, key: str) -> None:
        title, factory = self.factories[key]
        if key not in self.pages:
            self.pages[key] = factory()
            self.stack.add_named(self.pages[key], key)
        page = self.pages[key]
        if hasattr(page, "on_show"):
            page.on_show()
        self.stack.set_visible_child_name(key)
        self.content_page.set_title(title)
        row = self.listbox.get_first_child()
        while row:
            if getattr(row, "page_key", None) == key:
                self.listbox.select_row(row)
            row = row.get_next_sibling()

    # ---------------------------------------------------------------- helpers
    def toast(self, text: str) -> None:
        self.toasts.add_toast(Adw.Toast(title=text, timeout=3))

    def state_changed(self, source=None) -> None:
        """Stored state changed on one page: let the other pages refresh when next shown."""
        for page in self.pages.values():
            if page is source or (source is not None and source.is_ancestor(page)):
                continue                 # the page the change came from is already up to date
            if hasattr(page, "mark_stale"):
                page.mark_stale()

    def rebuild(self) -> None:
        """Throw away every page (after an import) and start again."""
        for page in self.pages.values():
            self.stack.remove(page)
        self.pages.clear()
        self.show_page("today")


class App(Adw.Application):
    def __init__(self):
        super().__init__(application_id=APP_ID, flags=Gio.ApplicationFlags.DEFAULT_FLAGS)
        self.store: Store | None = None
        self.window: Window | None = None

    def do_startup(self):
        Adw.Application.do_startup(self)
        folder = os.path.join(GLib.get_user_data_dir(), "phl245")
        os.makedirs(folder, exist_ok=True)
        self.store = Store(os.path.join(folder, "study.sqlite"))
        install_css()
        for name, handler in (("export", self.on_export), ("import", self.on_import),
                              ("about", self.on_about)):
            action = Gio.SimpleAction.new(name, None)
            action.connect("activate", handler)
            self.add_action(action)
        quit_action = Gio.SimpleAction.new("quit", None)
        quit_action.connect("activate", lambda *_: self.quit())
        self.add_action(quit_action)
        self.set_accels_for_action("app.quit", ["<primary>q"])

    def do_shutdown(self):
        if self.store:
            self.store.close()
            self.store = None
        Adw.Application.do_shutdown(self)

    def do_activate(self):
        if not self.window:
            self.window = Window(self)
        self.window.present()
        if os.environ.get("PHL245_SELFTEST"):
            GLib.timeout_add(400, self._selftest)

    def _selftest(self) -> bool:
        """Open every page once, change and restore one piece of state, then quit.
        Run by the build's smoke test (PHL245_SELFTEST=1); any exception fails it."""
        try:
            win = self.window
            for key in list(win.factories):
                win.show_page(key)
            vid = win.videos[0]["id"]
            before = self.store.video(vid)["watched"]
            self.store.set_watched(vid, True)
            win.state_changed()
            win.show_page("today")
            self.store.set_watched(vid, bool(before))
            text = self.store.export_json()
            parse_backup(backup_text(text.encode("utf-8")))
            for bad in (b"\xff\xfe", b"[" * 100000, b'{"app": "phl245-study", "schema": 1}'):
                try:
                    parse_backup(backup_text(bad))
                    raise AssertionError("a bad backup was accepted")
                except ImportProblem:
                    pass
            # a change on one page must reach the others
            win.show_page("videos")
            win.show_page("today")
            for key, page in win.pages.items():
                if hasattr(page, "videos_page"):
                    page.videos_page.stale = False
                elif hasattr(page, "mark_stale"):
                    page.stale = False
            win.state_changed(win.pages["videos"])
            assert win.pages["today"].stale and not win.pages["videos"].stale
            assert win.pages["unit1"].videos_page.stale
            for page in win.pages.values():
                if hasattr(page, "selftest"):
                    page.selftest()
            self._selftest_import()
            print(f"SELFTEST OK: {len(win.pages)} pages")
        except Exception:                                  # noqa: BLE001 - report and fail
            import traceback
            traceback.print_exc()
            print("SELFTEST FAILED")
            self.exit_code = 1
        self.quit()
        return False

    def _selftest_import(self) -> None:
        """Read backup files through the real Gio streams: a good one is checked once and restored
        from that same document; bad ones, and an endless one that reports size 0, are refused."""
        import shutil
        import tempfile
        import time
        context = GLib.MainContext.default()

        def read(gfile):
            out = []
            self.read_backup_file(gfile, lambda doc, problem: out.append((doc, problem)))
            deadline = time.monotonic() + 30
            while not out and time.monotonic() < deadline:
                context.iteration(False)
                time.sleep(0.001)
            assert out, "the file was never read"
            return out[0]

        folder = tempfile.mkdtemp(prefix="phl245-selftest-")
        try:
            def file_with(name, data):
                path = os.path.join(folder, name)
                with open(path, "wb") as fh:
                    fh.write(data)
                return Gio.File.new_for_path(path)

            before = self.store.export_data()
            doc, problem = read(file_with("good.json", self.store.export_json().encode("utf-8")))
            assert problem is None and doc is not None, problem
            self.store.import_document(doc)                  # no second parse
            after = self.store.export_data()
            assert all(before[t] == after[t] for t in ("video", "card", "attempt", "proof"))
            for name, data in (("text.json", b"not json"), ("deep.json", b"[" * 100000),
                               ("utf.json", b"\xff\xfe"), ("empty.json", b""),
                               ("other.json", b'{"app": "phl245-study", "schema": 1}')):
                doc, problem = read(file_with(name, data))
                assert doc is None and problem, name
            doc, problem = read(Gio.File.new_for_path("/dev/zero"))   # reports size 0, never ends
            assert doc is None and f"larger than {MAX_BACKUP_BYTES // (1024 * 1024)} MB" in problem, problem
            big = os.path.join(folder, "big.json")
            with open(big, "wb") as fh:
                fh.truncate(MAX_BACKUP_BYTES + 1)
            doc, problem = read(Gio.File.new_for_path(big))
            assert doc is None and "larger than" in problem, problem
            doc, problem = read(Gio.File.new_for_path(os.path.join(folder, "missing.json")))
            assert doc is None and "could not be read" in problem, problem
        finally:
            shutil.rmtree(folder, ignore_errors=True)

    # ------------------------------------------------------------ backup
    def on_export(self, *_):
        dialog = Gtk.FileDialog(title="Export backup", initial_name="phl245-study-backup.json")

        def done(dlg, result):
            try:
                gfile = dlg.save_finish(result)
            except GLib.Error:
                return                                   # cancelled
            try:
                payload = self.store.export_json().encode("utf-8")
                gfile.replace_contents(payload, None, False, Gio.FileCreateFlags.REPLACE_DESTINATION, None)
            except GLib.Error as err:
                self.window.toast(f"Export failed: {err.message}")
                return
            self.window.toast("Backup exported")

        dialog.save(self.window, None, done)

    def on_import(self, *_):
        dialog = Gtk.FileDialog(title="Import backup")

        def picked(dlg, result):
            try:
                gfile = dlg.open_finish(result)
            except GLib.Error:
                return
            self.read_backup_file(gfile, checked)

        def checked(doc, problem):
            if problem:
                self._alert("Import failed", f"{problem}\n\nNothing was changed.")
            else:
                self._confirm_restore(doc)

        dialog.open(self.window, None, picked)

    def read_backup_file(self, gfile, done) -> None:
        """Read a backup file without blocking the window, then call done(doc, None) with the parsed
        and checked document, or done(None, message). The size limit is enforced on the bytes
        actually read, never on the size the file system reports (it can be zero or wrong). The
        parse and check run once, here, on the main thread; the restore uses the same document."""
        def opened(source, result):
            try:
                stream = source.read_finish(result)
            except GLib.Error as err:
                done(None, f"The file could not be read: {err.message}")
                return
            read_limited(stream, MAX_BACKUP_BYTES, got)

        def got(data, error):
            if isinstance(error, TooLarge):
                done(None, f"The file is larger than {MAX_BACKUP_BYTES // (1024 * 1024)} MB, "
                           "so it cannot be a backup from this app.")
                return
            if error is not None:
                message = error.message if isinstance(error, GLib.Error) else str(error)
                done(None, f"The file could not be read: {message}")
                return
            try:
                doc = parse_backup(backup_text(data))
            except ImportProblem as err:
                done(None, str(err))
                return
            done(doc, None)

        gfile.read_async(GLib.PRIORITY_DEFAULT, None, opened)

    def _confirm_restore(self, doc) -> None:
        confirm = Adw.AlertDialog(
            heading="Replace your study data?",
            body="Importing replaces the watched ticks, notes, flashcard schedule, quiz history "
                 "and saved proofs in this app with the ones in the backup.")
        confirm.add_response("cancel", "Cancel")
        confirm.add_response("replace", "Replace")
        confirm.set_response_appearance("replace", Adw.ResponseAppearance.DESTRUCTIVE)
        confirm.set_close_response("cancel")

        def answered(c, res):
            if c.choose_finish(res) != "replace":
                return
            try:
                counts = self.store.import_document(doc)   # the document checked when it was read
            except ImportProblem as err:
                self._alert("Import failed", f"{err}\n\nNothing was changed.")
                return
            self.window.rebuild()
            self.window.toast(f"Backup imported: {counts['video']} videos, {counts['card']} cards")

        confirm.choose(self.window, None, answered)

    def _alert(self, heading: str, body: str) -> None:
        dlg = Adw.AlertDialog(heading=heading, body=body)
        dlg.add_response("ok", "OK")
        dlg.present(self.window)

    def on_about(self, *_):
        about = Adw.AboutDialog(
            application_name="PHL245 Study", application_icon=APP_ID, version=VERSION,
            comments="A personal study companion for PHL245 (Modern Symbolic Logic), built from "
                     "the lecturer's public videos.\n\nNot an official course resource. Content "
                     "marked “reconstructed” was rebuilt from speech-only captions and may "
                     "differ from what was shown on screen.")
        about.present(self.window)


def main() -> int:
    app = App()
    app.exit_code = 0
    status = app.run(sys.argv)
    return status or app.exit_code
