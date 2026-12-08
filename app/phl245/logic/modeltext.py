"""The text form of a finite model, as the student types it and as the app shows it. No GTK.

The layout is the lecturer's (research/frames/abf35OSir08.md section 7, AaXeebepbb4.md sections 7 and 8,
Bl8xnPVtBIE.md, 9SGItsKGms4.md): one line per letter, the universe first,

    UD: {0, 1, 2}
    F: {1, 2}
    M: {(0,0), (1,2)}
    B: { }
    a: 0

members are the numerals 0, 1, 2 ... (the lecturer: use numbers, not letters, for the members
[abf35OSir08 09:45]); a one-place predicate gets a set of members, a many-place one a set of ordered
tuples in round brackets; a name letter gets one member with no set brackets ("a name letter isn't a
set" [abf35OSir08 19:39]); a sentence letter gets T or F (the slide writes `P = T`, abf35OSir08.md
section 9). The empty extension is `{ }` (OCbafT5WnJ8.md section 9, `B¹: {  }`).

The reader is forgiving about what the lecturer's own boards vary in: spaces, a missing closing brace
(he leaves sets open while working), commas or spaces between members, `(0,1)`, `(0 1)` or `(01)` for a
pair, superscripts giving the number of places (`F¹:`, `L²:`, `a⁰:`, even `C⁰:` for the name c, as on
the board of 9SGItsKGms4), `=` instead of `:`, `true`/`false` for T/F, `∅` for the empty set, `;`
between entries. It is strict about meaning, and says exactly what is wrong, line by line: a tuple of
the wrong length, a member outside the UD, a letter the sentences do not use, a letter they use that the
model leaves out, a set given to a name letter, a number of places that does not fit the letter (a
sentence letter and the UD take none), an empty place between commas. Every member, wherever it stands,
is read by one rule (_numeral): the ASCII digits 0 to 9, no leading zero; anything else (², ٠, ０, 00) is
a ModelTextError, never a crash.

Operation symbols are not supported: no board of Unit 9 shows an operation in a model (every frame file
for the unit's model videos says so), so this tool does not take sentences with operation symbols.
"""

from __future__ import annotations

import re

from .models import Model, Signature
from .syntax import NAME_LETTERS, PREDICATE_LETTERS, SENTENCE_LETTERS

MAX_UD = 4                 # most members a typed model may have (the lectures use 2 or 3)
MAX_MODEL_TEXT = 4000      # longest model text read, in characters
MAX_PROBLEMS_SHOWN = 12    # most problems listed at once in an error

_SUPERSCRIPTS = str.maketrans("⁰¹²³⁴⁵⁶⁷⁸⁹", "0123456789")
_KEY = re.compile(r"^\s*(UD|ud|Ud|[A-Za-z])\s*([⁰¹²³⁴⁵⁶⁷⁸⁹]+|[0-9]+)?\s*([:=])\s*(.*?)\s*$")
_WORDS = {0: "no", 1: "one", 2: "two", 3: "three", 4: "four", 5: "five", 6: "six"}
_TRUE = {"t", "true", "⊤"}
_FALSE = {"f", "false", "⊥"}


class ModelTextError(ValueError):
    """The text is not a usable model. `problems` lists every problem found, each a full sentence."""

    def __init__(self, problems: list[str]):
        self.problems = problems[:MAX_PROBLEMS_SHOWN]
        if len(problems) > MAX_PROBLEMS_SHOWN:
            self.problems.append(f"… and {len(problems) - MAX_PROBLEMS_SHOWN} more.")
        super().__init__(" ".join(self.problems))


def _places(k: int) -> str:
    return f"{_WORDS.get(k, k)}-place"


def _ud_text(size: int) -> str:
    return "{" + ", ".join(str(d) for d in range(size)) + "}"


def _example_tuple(k: int) -> str:
    return "(" + ",".join(str(i % 2) for i in range(k)) + ")"


def _entries(text: str) -> list[tuple[int, str]]:
    """(line number, text) of every non-blank entry: lines, or parts of a line between semicolons."""
    out = []
    for n, line in enumerate(text.splitlines(), 1):
        for part in line.split(";"):
            if part.strip():
                out.append((n, part.strip()))
    return out


def _strip_braces(value: str) -> tuple[str, bool]:
    """The inside of a set (the braces may be missing at either end) and whether it had any brace."""
    v = value.strip()
    braced = False
    if v.startswith("{"):
        v, braced = v[1:], True
    if v.endswith("}"):
        v, braced = v[:-1], True
    return v, braced


DIGITS = "0123456789"        # the only digits a member may be written with (not ², ٠ or ０)


def _numeral(text: str, where: str, problems: list) -> int | None:
    """The member written as `text`, read by the one rule used for every member in a model (UD, set,
    ordered tuple, name letter): ASCII digits only, no leading zero. Otherwise None, with the problem
    added to `problems`."""
    if not text or any(c not in DIGITS for c in text):
        bad = next((c for c in text if c not in DIGITS), text) or "nothing"
        problems.append(f"{where}: “{bad}” is not a member: the members of the universe are the "
                        "numerals 0, 1, 2 …, typed with the ordinary digits 0 to 9.")
        return None
    if len(text) > 1 and text[0] == "0":
        problems.append(f"{where}: {text} is not a member: write the member {int(text)} as {int(text)}, not "
                        f"{text} (members are separated by commas, like {{0, 1}}).")
        return None
    return int(text)


def _empty_place(where: str, inside: str) -> str:
    return (f"{where}: there is an empty place between two commas (or a comma at the start or end) in "
            f"“{inside.strip()[:30]}”: every comma must separate two members.")


def _read_tuple(body: str, where: str, problems: list) -> tuple | None:
    """The members of an ordered tuple written (0,1), (0 1) or (01)."""
    fields = body.split(",")
    if len(fields) > 1 and any(not f.strip() for f in fields):
        problems.append(_empty_place(where, "(" + body + ")"))
        return None
    parts = [p for f in fields for p in f.split()]
    if len(parts) == 1 and len(parts[0]) > 1 and all(c in DIGITS for c in parts[0]):
        parts = list(parts[0])                 # (01) as in the expansion notation G(01)
    if not parts:
        problems.append(f"{where}: “()” is an empty tuple; an ordered tuple lists members, like "
                        "(0,1).")
        return None
    members = []
    for p in parts:
        d = _numeral(p, where, problems)
        if d is None:
            return None
        members.append(d)
    return tuple(members)


def _read_members(inside: str, where: str, problems: list) -> list | None:
    """The items of a set's inside: ints for bare members, tuples of ints for ordered tuples. Members
    are separated by commas or spaces; a comma with no member before or after it is an error."""
    items, i = [], 0
    after_comma = True               # at the start, or just after a comma: a member must come next
    touching = False                 # straight after a member, with no comma or space since
    while i < len(inside):
        ch = inside[i]
        if touching and (ch == "(" or ch in DIGITS):
            problems.append(f"{where}: “{inside[max(0, i - 4):i + 4].strip()}” runs two members together; "
                            "put a comma or a space between members, like {0, 1} or {(0,1), (1,1)}.")
            return None
        touching = False
        if ch.isspace():
            i += 1
        elif ch == ",":
            if after_comma:
                problems.append(_empty_place(where, inside))
                return None
            after_comma = True
            i += 1
        elif ch == "(":
            close = inside.find(")", i)
            if close < 0:
                problems.append(f"{where}: the ordered tuple starting “{inside[i:i + 8]}” is never "
                                "closed with “)”.")
                return None
            body = inside[i + 1:close]
            if "(" in body:
                problems.append(f"{where}: there is a “(” inside an ordered tuple.")
                return None
            t = _read_tuple(body, where, problems)
            if t is None:
                return None
            items.append(t)
            after_comma = False
            touching = True
            i = close + 1
        elif ch in DIGITS:
            j = i
            while j < len(inside) and inside[j] in DIGITS:
                j += 1
            d = _numeral(inside[i:j], where, problems)
            if d is None:
                return None
            items.append(d)
            after_comma = False
            touching = True
            i = j
        elif ch == ")":
            problems.append(f"{where}: there is a “)” with no “(” before it.")
            return None
        elif ch.isdigit() or ch.isnumeric():
            _numeral(ch, where, problems)
            return None
        else:
            problems.append(f"{where}: “{ch}” cannot be part of a set here: write members as numerals "
                            "separated by commas, like {0, 1}, and ordered tuples in round brackets, "
                            "like {(0,1), (1,1)}.")
            return None
    if after_comma and items:
        problems.append(_empty_place(where, inside))
        return None
    return items


def _member_problem(d, size: int) -> str | None:
    if d >= size:
        return f"{d} is not a member of the UD {_ud_text(size)}"
    return None


def parse_model_text(text: str, sig: Signature, max_size: int = MAX_UD) -> Model:
    """Read a model typed by the student for sentences with the letters of `sig`. Returns a Model, or
    raises ModelTextError listing every problem (see the module comment for what is accepted)."""
    if len(text) > MAX_MODEL_TEXT:
        raise ModelTextError([f"The model is longer than {MAX_MODEL_TEXT} characters, which is the "
                              "limit."])
    if sig.ops:
        raise ModelTextError(["The sentences have an operation symbol, and this tool does not take "
                              "operations (no Unit 9 board shows one in a model)."])
    problems: list[str] = []
    preds = {p: k for p, k in sig.preds}
    names, atoms = set(sig.names), set(sig.atoms)
    seen: dict[str, int] = {}            # key -> line where it was given
    size = None
    raw: list[tuple[int, str, str, str, str]] = []   # (line, kind, letter, places text, value)
    for n, entry in _entries(text):
        where = f"Line {n}"
        if entry.startswith("=") or entry.lower().startswith("identity"):
            problems.append(f"{where}: identity is not part of a model. The lecturer: do not include "
                            "it in your models; = always means “the same member”.")
            continue
        m = _KEY.match(entry)
        if not m:
            problems.append(f"{where}: “{entry[:30]}” is not a line of a model. Write a letter, a colon "
                            "and its value, like UD: {0, 1} or F: {0} or a: 0.")
            continue
        key, places, _sep, value = m.groups()
        places = places.translate(_SUPERSCRIPTS) if places else None
        if places is not None and _numeral(places, where, []) is None:
            problems.append(f"{where}: “{key}{m.group(2)}” is not a letter with its number of places: "
                            f"write the number of places without a leading zero, like {key}¹.")
            continue
        if key.upper() == "UD":
            if places is not None:
                problems.append(f"{where}: the UD takes no number after it: write UD: {_ud_text(2)}.")
                continue
            if "UD" in seen:
                problems.append(f"{where}: the UD is given twice (also on line {seen['UD']}).")
                continue
            seen["UD"] = n
            size = _read_ud(value, where, max_size, problems)
            continue
        if places == "0" and key.isupper() and key.lower() in NAME_LETTERS:
            key = key.lower()                # C⁰: 0 on the board of 9SGItsKGms4 is the name c
        if key in seen:
            problems.append(f"{where}: {key} is given twice (also on line {seen[key]}).")
            continue
        seen[key] = n
        if key in SENTENCE_LETTERS:
            kind = "atom"
            if places not in (None, "0"):
                problems.append(f"{where}: {key} is a sentence letter, which takes no places; write "
                                f"{key}: T or {key}: F.")
                continue
        elif key in PREDICATE_LETTERS:
            kind = "pred"
        elif key in NAME_LETTERS:
            kind = "name"
        else:
            problems.append(f"{where}: {key} is not a predicate letter (A to O), a name letter (a to h) "
                            "or a sentence letter (P to Z). Variables (i to z) get no value in a model.")
            continue
        raw.append((n, kind, key, places, value))
    if size is None and "UD" not in seen:
        problems.insert(0, f"Start with the universe of discourse, like UD: {_ud_text(2)}.")
    result_preds, result_names, result_atoms = {}, {}, {}
    for n, kind, key, places, value in raw:
        where = f"Line {n} ({key})"
        used = (key in preds) if kind == "pred" else (key in names) if kind == "name" else (key in atoms)
        if not used:
            what = {"pred": "predicate letter", "name": "name letter", "atom": "sentence letter"}[kind]
            problems.append(f"{where}: the sentences do not use the {what} {key}, so the model must not "
                            "give it a value. Take this line out.")
            continue
        if kind == "pred":
            k = preds[key]
            if places is not None and int(places) != k:
                problems.append(f"{where}: {key} is {_places(k)} in the sentences, but the line marks it "
                                f"as {_places(int(places))}.")
                continue
            ext = _read_extension(value, key, k, size, where, problems)
            if ext is not None:
                result_preds[key] = ext
        elif kind == "name":
            if places is not None and places != "0":
                problems.append(f"{where}: {key} is a name letter, which takes no places; write {key}: 0.")
                continue
            d = _read_name(value, key, size, where, problems)
            if d is not None:
                result_names[key] = d
        else:
            v = value.strip().lower()
            if v in _TRUE:
                result_atoms[key] = True
            elif v in _FALSE:
                result_atoms[key] = False
            else:
                problems.append(f"{where}: {key} is a sentence letter: give it T or F, like {key}: T.")
    for p, k in sig.preds:
        if p not in seen:
            hint = "{ }" if k == 1 else "{" + _example_tuple(k) + "}"
            problems.append(f"The sentences use the {_places(k)} predicate letter {p}, but the model "
                            f"gives it no extension: add a line like {p}: {hint} (write {p}: {{ }} if it "
                            "is empty).")
    for a in sig.names:
        if a not in seen:
            problems.append(f"The sentences use the name letter {a}, but the model gives it no member: "
                            f"add a line like {a}: 0.")
    for s in sig.atoms:
        if s not in seen:
            problems.append(f"The sentences use the sentence letter {s}, but the model gives it no truth "
                            f"value: add {s}: T or {s}: F.")
    if problems:
        raise ModelTextError(problems)
    return Model(size, result_preds, result_atoms, result_names)


def _read_ud(value: str, where: str, max_size: int, problems: list) -> int | None:
    inside, _ = _strip_braces(value)
    if "{" in inside or "}" in inside:
        problems.append(f"{where}: the UD is one set of members, like {_ud_text(2)}.")
        return None
    items = _read_members(inside, where, problems)
    if items is None:
        return None
    if not items:
        problems.append(f"{where}: a universe of discourse must have at least one member, like "
                        f"{_ud_text(1)}.")
        return None
    if any(isinstance(x, tuple) for x in items):
        problems.append(f"{where}: the UD lists members, not ordered tuples.")
        return None
    members = set(items)
    size = len(members)
    if members != set(range(size)):
        problems.append(f"{where}: the members of the UD are numbered from 0 with no gaps: "
                        f"{_ud_text(min(max(size, 1), max_size))}, not {{{', '.join(map(str, sorted(members)))}}}.")
        return None
    if size > max_size:
        problems.append(f"{where}: this tool takes a UD of at most {max_size} members "
                        f"({_ud_text(max_size)}); the lectures use two or three.")
        return None
    return size


def _read_extension(value: str, key: str, k: int, size: int | None, where: str,
                    problems: list) -> frozenset | None:
    if value.strip() in ("∅", "Ø"):
        return frozenset()
    if not value.strip():
        problems.append(f"{where}: nothing after the colon. Write {key}: {{ }} if no "
                        f"{'member is' if k == 1 else 'tuple is'} in {key}.")
        return None
    inside, _ = _strip_braces(value)
    if "{" in inside or "}" in inside:
        problems.append(f"{where}: the extension of {key} is one set; a set inside a set is not used "
                        "in these models.")
        return None
    v = value.strip()
    if not inside.strip() and not (len(v) >= 2 and v.startswith("{") and v.endswith("}")):
        # a lone brace is an unfinished set, not the empty one (review gate 3j, finding 2)
        problems.append(f"{where}: the set for {key} is not finished. Write {key}: {{ }} if no "
                        f"{'member is' if k == 1 else 'tuple is'} in {key}.")
        return None
    items = _read_members(inside, where, problems)
    if items is None:
        return None
    out, ok = set(), True
    for x in items:
        if k == 1:
            if isinstance(x, tuple):
                if len(x) != 1:
                    problems.append(f"{where}: {key} is a one-place predicate, so its extension is a set "
                                    f"of members like {{0, 1}}, not of ordered tuples like "
                                    f"({','.join(map(str, x))}).")
                    ok = False
                    continue
                x = x[0]
            bad = _member_problem(x, size) if size is not None else None
            if bad:
                problems.append(f"{where}: {bad}.")
                ok = False
                continue
            out.add((x,))
        else:
            if not isinstance(x, tuple):
                problems.append(f"{where}: {key} is a {_places(k)} predicate, so each member of its "
                                f"extension is an ordered {'pair' if k == 2 else 'tuple'} like "
                                f"{_example_tuple(k)}, not the single member {x}.")
                ok = False
                continue
            if len(x) != k:
                problems.append(f"{where}: ({','.join(map(str, x))}) has {_WORDS.get(len(x), len(x))} "
                                f"member{'s' if len(x) != 1 else ''}, but {key} is {_places(k)}: each "
                                f"tuple in it needs exactly {_WORDS.get(k, k)}, like {_example_tuple(k)}.")
                ok = False
                continue
            bad = next((_member_problem(d, size) for d in x if size is not None
                        and _member_problem(d, size)), None)
            if bad:
                problems.append(f"{where}: in ({','.join(map(str, x))}), {bad}.")
                ok = False
                continue
            out.add(x)
    return frozenset(out) if ok and size is not None else None


def _read_name(value: str, key: str, size: int | None, where: str, problems: list) -> int | None:
    v = value.strip()
    if not v:
        problems.append(f"{where}: give the member that {key} picks out, like {key}: 0.")
        return None
    if "{" in v or "}" in v:
        problems.append(f"{where}: {key} is a name letter: it picks out one member, so it gets no set "
                        f"brackets (“a name letter isn't a set”). Write {key}: {v.strip('{} ') or '0'}.")
        return None
    if not all(c.isdigit() or c.isnumeric() for c in v):
        problems.append(f"{where}: {key} is a name letter: give it one member of the UD, like {key}: 0.")
        return None
    d = _numeral(v, where, problems)
    if d is None:
        return None
    if size is not None:
        bad = _member_problem(d, size)
        if bad:
            problems.append(f"{where}: {bad}.")
            return None
    return d


# ------------------------------------------------------------------------- writing

def _set_text(items: list[str]) -> str:
    return "{" + ", ".join(items) + "}" if items else "{ }"


def format_model(model: Model, sig: Signature | None = None) -> str:
    """The model in the lecturer's layout: UD, the predicate letters (alphabetical), the name letters,
    then the sentence letters; `{ }` for an empty extension, T/F for a sentence letter. With `sig`,
    a predicate letter of the signature the model leaves out is written as empty. When that text is
    longer than the model box reads (MAX_MODEL_TEXT) and every member is one digit, the ordered tuples
    are written in the compact form the reader also takes, (012) for (0,1,2), separated by spaces."""
    text = _format(model, sig, compact=False)
    if len(text) > MAX_MODEL_TEXT and model.size <= len(DIGITS):
        text = _format(model, sig, compact=True)
    return text


def _format(model: Model, sig: Signature | None, compact: bool) -> str:
    lines = [f"UD: {_ud_text(model.size)}"]
    preds = dict(model.preds)
    for p, _k in (sig.preds if sig else ()):
        preds.setdefault(p, frozenset())
    for p in sorted(preds):
        ext = sorted(preds[p])
        if ext and len(ext[0]) == 1:
            lines.append(f"{p}: {_set_text([str(t[0]) for t in ext])}")
        elif compact and ext:
            lines.append(f"{p}: {{" + " ".join("(" + "".join(map(str, t)) + ")" for t in ext) + "}")
        else:
            lines.append(f"{p}: {_set_text(['(' + ','.join(map(str, t)) + ')' for t in ext])}")
    for a in sorted(model.names):
        lines.append(f"{a}: {model.names[a]}")
    for s in sorted(model.atoms):
        lines.append(f"{s}: {'T' if model.atoms[s] else 'F'}")
    return "\n".join(lines)


def editor_text(model: Model, sig: Signature | None = None) -> tuple[str, str | None]:
    """The model as the page shows it (format_model), and None when that text can be typed or pasted
    into the model box as it stands, otherwise one sentence saying why it cannot: more members than the
    box reads (MAX_UD) or more characters (MAX_MODEL_TEXT)."""
    text = format_model(model, sig)
    if model.size > MAX_UD:
        return text, (f"It has {model.size} members; this page reads models of at most {MAX_UD}, so it "
                      "cannot be typed into the model box.")
    if len(text) > MAX_MODEL_TEXT:
        return text, (f"It is {len(text):,} characters long; the model box reads at most "
                      f"{MAX_MODEL_TEXT:,}, so it cannot be pasted into it.")
    return text, None


def skeleton(sig: Signature, size: int = 2) -> str:
    """An empty model to start from, as the lecturer sets one up before filling it in [abf35OSir08
    18:34]: the UD (two members to begin with), each predicate letter with an empty set, each name
    letter and sentence letter with nothing yet."""
    lines = [f"UD: {_ud_text(size)}"]
    lines += [f"{p}: {{ }}" for p, _k in sig.preds]
    lines += [f"{a}: " for a in sig.names]
    lines += [f"{s}: " for s in sig.atoms]
    return "\n".join(lines)


def letters_help(sig: Signature) -> str:
    """One sentence saying what each letter of the sentences needs in the model."""
    parts = []
    for p, k in sig.preds:
        parts.append(f"{p} is {_places(k)} (a set of {'members' if k == 1 else 'ordered ' + ('pairs' if k == 2 else 'tuples')}"
                     f"{'' if k == 1 else ', like ' + _example_tuple(k)})")
    for a in sig.names:
        parts.append(f"{a} is a name letter (one member, no braces)")
    for s in sig.atoms:
        parts.append(f"{s} is a sentence letter (T or F)")
    return "; ".join(parts) + "." if parts else ""
