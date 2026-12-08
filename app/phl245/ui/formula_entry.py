"""A text entry for formulas with a row of symbol buttons."""

from __future__ import annotations

from .common import Gtk

SYMBOLS = [("∼", "not (also typed ~)"), ("∧", "and (also typed &)"), ("∨", "or (also typed |)"),
           ("→", "if … then (also typed ->)"), ("↔", "if and only if (also typed <->)"),
           ("(", "opening parenthesis"), (")", "closing parenthesis")]
PREDICATE_SYMBOLS = [("∀", "for all (also typed @)"), ("∃", "there exists (also typed $)"),
                     ("=", "identity"), ("≠", "not identical (also typed !=)")]
# What the tokenizer (logic/syntax.py _ALIASES) reads as each symbol, shown under a predicate entry.
PREDICATE_HINT = ("Typing shortcuts: @ for ∀, $ for ∃, ~ for ∼, & for ∧, | for ∨, -> for →, <-> for ↔, "
                  "!= for ≠. A predicate with two or more terms takes them in brackets: L(ab), L(xy).")
# Operation terms (logic/syntax.py: letters a to h followed by bracketed terms), shown where they are read.
OPERATION_HINT = (" An operation term is a letter a to h followed by its terms in brackets: a(x), b(xy). "
                  "It goes where a name goes: Fa(x), L(a(e)e), a(x)=c.")


class FormulaEntry(Gtk.Box):
    def __init__(self, on_activate=None, predicate: bool = False, placeholder: str = "Type a sentence",
                 operations: bool = True):
        """`operations=False` leaves operation terms out of the typing help, for an entry whose tool
        does not read them."""
        super().__init__(orientation=Gtk.Orientation.VERTICAL, spacing=6)
        self.entry = Gtk.Entry(placeholder_text=placeholder, hexpand=True)
        self.entry.add_css_class("formula")
        self.entry.update_property([Gtk.AccessibleProperty.LABEL], [placeholder])
        if on_activate:
            self.entry.connect("activate", lambda *_: on_activate())
        self.append(self.entry)
        bar = Gtk.Box(spacing=4)
        for sym, tip in SYMBOLS + (PREDICATE_SYMBOLS if predicate else []):
            btn = Gtk.Button(label=sym, tooltip_text=f"Insert {sym}: {tip}", focus_on_click=False)
            btn.add_css_class("formula")
            btn.update_property([Gtk.AccessibleProperty.LABEL], [f"Insert {tip}"])
            btn.connect("clicked", lambda _b, s=sym: self.insert(s))
            bar.append(btn)
        self.append(bar)
        if predicate:
            hint = Gtk.Label(label=PREDICATE_HINT + (OPERATION_HINT if operations else ""),
                             xalign=0, wrap=True)
            hint.add_css_class("caption")
            hint.add_css_class("dim-label")
            self.append(hint)

    def insert(self, sym: str) -> None:
        text = self.entry.get_text()
        pos = self.entry.get_position()
        self.entry.set_text(text[:pos] + sym + text[pos:])
        self.entry.grab_focus_without_selecting()
        self.entry.set_position(pos + len(sym))

    def get_text(self) -> str:
        return self.entry.get_text()

    def set_text(self, text: str) -> None:
        self.entry.set_text(text)
