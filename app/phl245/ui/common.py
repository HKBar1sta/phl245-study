"""Small GTK helpers shared by the pages."""

from __future__ import annotations

import gi

gi.require_version("Gtk", "4.0")
gi.require_version("Adw", "1")
from gi.repository import Adw, Gdk, GLib, Gtk  # noqa: E402


def icon_button(icon: str, tooltip: str, callback, *css: str) -> Gtk.Button:
    btn = Gtk.Button(icon_name=icon, tooltip_text=tooltip, valign=Gtk.Align.CENTER)
    btn.add_css_class("flat")
    for c in css:
        btn.add_css_class(c)
    btn.update_property([Gtk.AccessibleProperty.LABEL], [tooltip])
    btn.connect("clicked", lambda *_: callback())
    return btn


def scrolled_clamp(child: Gtk.Widget, width: int = 820) -> Gtk.ScrolledWindow:
    clamp = Adw.Clamp(maximum_size=width, tightening_threshold=width - 200, child=child,
                      margin_top=18, margin_bottom=24, margin_start=12, margin_end=12)
    return Gtk.ScrolledWindow(hscrollbar_policy=Gtk.PolicyType.NEVER, vexpand=True, child=clamp)


def copy_text(text: str) -> None:
    clipboard = Gdk.Display.get_default().get_clipboard()
    provider = Gdk.ContentProvider.new_for_bytes(
        "text/plain;charset=utf-8", GLib.Bytes.new(text.encode("utf-8")))
    clipboard.set_content(provider)


def open_uri(window: Gtk.Window, uri: str, on_error=None) -> None:
    def done(launcher, result):
        try:
            launcher.launch_finish(result)
        except GLib.Error as err:
            # closing the "open with" dialog is the user's answer, not a failure: nothing more is
            # tried and nothing is reported (review gate 3k2)
            if any(err.matches(Gtk.dialog_error_quark(), code)
                   for code in (Gtk.DialogError.DISMISSED, Gtk.DialogError.CANCELLED)):
                return
            if on_error:
                on_error(err.message)

    Gtk.UriLauncher.new(uri).launch(window, None, done)


def open_video(window: Gtk.Window, video_id: str, seconds: int | None = None, on_error=None) -> None:
    """Open a course video in the FreeTube app. When the desktop cannot hand the link to FreeTube (it is
    not installed, or the request is refused), fall back to the ordinary YouTube link, which opens in
    the web browser."""
    from .. import data

    def fallback(_message):
        open_uri(window, data.video_url(video_id, seconds), on_error)

    open_uri(window, data.freetube_url(video_id, seconds), fallback)


def label(text: str, *css: str, wrap: bool = True, selectable: bool = False, **props) -> Gtk.Label:
    lbl = Gtk.Label(label=text, xalign=0, wrap=wrap, selectable=selectable, **props)
    if wrap:
        lbl.set_wrap_mode(2)  # Pango.WrapMode.WORD_CHAR
    for c in css:
        lbl.add_css_class(c)
    return lbl


CSS = """
.formula { font-family: monospace; font-size: 1.15em; }
.formula-big { font-family: monospace; font-size: 1.6em; }
.card-face { font-size: 1.25em; }
.badge { font-size: 0.8em; padding: 1px 8px; border-radius: 9px; background: alpha(currentColor, 0.1); }
.badge.warn { background: alpha(@warning_color, 0.25); }
.cell { min-width: 2.2em; min-height: 2em; padding: 0; font-family: monospace; }
.cell.wrong { background: alpha(@error_color, 0.3); }
.cell.right { background: alpha(@success_color, 0.25); }
.tt-head { font-family: monospace; font-weight: bold; padding: 2px 6px; }
.tt-main { color: @accent_color; }
.tt-given { font-family: monospace; padding: 2px 8px; }
.verdict-good { color: @success_color; font-weight: bold; }
.verdict-bad { color: @error_color; font-weight: bold; }
.verdict-neutral { font-weight: bold; }
.notes-section { margin-top: 12px; }
"""


def install_css() -> None:
    provider = Gtk.CssProvider()
    provider.load_from_string(CSS)
    Gtk.StyleContext.add_provider_for_display(
        Gdk.Display.get_default(), provider, Gtk.STYLE_PROVIDER_PRIORITY_APPLICATION)


def clear(box: Gtk.Box) -> None:
    child = box.get_first_child()
    while child:
        box.remove(child)
        child = box.get_first_child()


def card_box(*children: Gtk.Widget, spacing: int = 8) -> Gtk.Box:
    box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=spacing)
    box.add_css_class("card")
    inner = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=spacing, margin_top=12,
                    margin_bottom=12, margin_start=14, margin_end=14)
    for c in children:
        inner.append(c)
    box.append(inner)
    box.inner = inner
    return box


BADGES = {
    ("lecture", "inferred"): ("Reconstructed from speech", "This was shown on screen, not read aloud. "
                              "It was rebuilt from what the lecturer says and may differ in detail."),
    ("lecture", "unclear"): ("Caption unclear", "The automatic captions are garbled or incomplete here. "
                             "Check the video."),
    ("textbook", "clear"): ("From the textbook", "From Parsons' textbook, not from the lectures."),
    ("textbook", "inferred"): ("From the textbook", "From Parsons' textbook, not from the lectures."),
    ("app", "clear"): ("Written for this app", "A practice item written for this app. "
                       "It applies a rule from the lectures; it is not the lecturer's own example."),
}


def _seconds(stamp: str) -> int:
    parts = [int(p) for p in stamp.split(":")]
    return parts[0] * 60 + parts[1]


def source_footer(win, item: dict) -> Gtk.Widget | None:
    """Badge and citation links for a content item; None when there is nothing to show."""
    from .. import data
    row = Adw.WrapBox(child_spacing=6, line_spacing=4) if hasattr(Adw, "WrapBox") else Gtk.FlowBox(
        selection_mode=Gtk.SelectionMode.NONE, column_spacing=6, row_spacing=4, max_children_per_line=12)
    count = 0
    badge = BADGES.get((item.get("source"), item.get("certainty")))
    if badge:
        lbl = Gtk.Label(label=badge[0], tooltip_text=badge[1], valign=Gtk.Align.CENTER)
        lbl.add_css_class("badge")
        if item.get("certainty") != "clear":
            lbl.add_css_class("warn")
        row.append(lbl)
        count += 1
    by_id = win.video_index
    for c in item.get("cite", []):
        if "v" in c:
            v = by_id.get(c["v"])
            name = (v["label"] or data.KIND_LABEL[v["kind"]]) if v else "Video"
            btn = Gtk.Button(label=f"▶ {name} · {c['t']}", valign=Gtk.Align.CENTER,
                             tooltip_text=f"Open “{v['title'] if v else c['v']}” at {c['t']}")
            btn.add_css_class("flat")
            btn.add_css_class("caption")
            btn.connect("clicked", lambda _b, c=c: open_video(
                win, c["v"], _seconds(c["t"]),
                lambda msg: win.toast(f"Could not open the link: {msg}")))
            row.append(btn)
        else:
            lbl = Gtk.Label(label=f"Parsons {c['b']}", valign=Gtk.Align.CENTER)
            lbl.add_css_class("caption")
            lbl.add_css_class("dim-label")
            row.append(lbl)
        count += 1
    return row if count else None
