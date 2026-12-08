"""Pure-Python parts of the practice pages (no GTK): grading a symbolization and reading a problem
typed into the truth-table tool. Kept here so that they can be unit-tested."""

from __future__ import annotations

import functools
import re

from . import semantics as sem
from .models import SignatureError, decide_monadic, describe_model, find_difference, is_monadic, signature
from .syntax import (NAME_LETTERS, SENTENCE_LETTERS, ParseError, alpha_equal,
                     free_variables, is_sentential, main_connective, numbered_occurrences, parse,
                     sentence_letters, show, split_top_level)

MAX_SENTENCES = 6      # most sentences (premises plus conclusion) in a problem typed into the table tool
MAX_CELLS = 400        # most cells to fill in: one per truth-table row under each connective

EQUIVALENCE_NOTE = (" The app only checks logical equivalence. The course also expects a symbolization "
                    "to follow the English closely, and the lecturer rejects padded answers (for "
                    "example, needless repetition), even when they are equivalent.")


def judge_symbolization(text: str, drill: dict) -> tuple[str, str]:
    """('right' | 'wrong' | 'error', message) for an attempted symbolization."""
    try:
        attempt = parse(text)
    except ParseError as err:
        return "error", f"Not a well-formed sentence: {err.message}."
    try:
        letters = set(sentence_letters(attempt))
        sem.letters_of(attempt)
    except ValueError:
        return "error", ("Use sentence letters and connectives only: the scheme of this sentence has no "
                         "predicate letters or names, so a quantifier, a predicate letter, a name or "
                         "identity cannot be used.")
    extra = letters - set(drill["scheme"])
    if extra:
        return "error", f"{', '.join(sorted(extra))} is not in the abbreviation scheme."
    try:
        key = parse(drill["answer"])
        sem.letters_of(key)
        if attempt == key:
            return "right", "Correct."
        all_letters = sorted(set(drill["scheme"]))
        for tva in sem.assignments(all_letters):
            a, k = sem.evaluate(attempt, tva), sem.evaluate(key, tva)
            if a != k:
                tf = lambda v: "true" if v else "false"   # noqa: E731
                return "wrong", (f"Not equivalent. When {sem.format_tva(tva)}, your sentence is "
                                 f"{tf(a)} but the English sentence is {tf(k)}.")
    except (ParseError, ValueError, KeyError, TypeError):
        return "error", ("The answer stored for this sentence cannot be used to check yours: it is "
                         "not a sentence over this scheme's letters.")
    return "right", f"Correct: logically equivalent to {show(key)}." + EQUIVALENCE_NOTE


# ------------------------------------------------------------ predicate symbolization
#
# A predicate drill's scheme has keys of these kinds (CONTENT_SCHEMA.md): a sentence letter "P"; a
# predicate letter with its number of places "F1", "L2" (the lecturer's slides write the places as
# {1}, {2} in the text, "D³: {1} drives {2} to {3}": research/frames/6k5HZo-IRyU.md, S8); a name
# letter "a" (or "a0": the slides write names with a superscript 0, "e⁰: Tom"); an operation symbol
# with its number of places "a1", "h2" ("a¹: the cousin of {1}", research/frames/jUQhAf-4RkI.md).

_PRED_KEY = re.compile(r"([A-O])([1-9])")
_OP_KEY = re.compile(r"([a-h])([0-3])")            # a0 is a name, a1 to a3 operation symbols
MAX_ALTERNATIVES = 12      # most alternatives a drill may list (the validator enforces it too)
_PLACE = re.compile(r"\{(\d+)\}")
_WORDS = {1: "one", 2: "two", 3: "three", 4: "four", 5: "five", 6: "six"}

STORED_KEY_PROBLEM = ("The answer stored for this sentence cannot be used to check yours: it is not a "
                      "sentence over this scheme's letters.")


def _terms(n: int) -> str:
    return f"{_WORDS.get(n, n)} term{'s' if n != 1 else ''}"


class Scheme:
    """An abbreviation scheme read from a content file: atoms {letter: text}, preds {letter: (places,
    text)}, names {letter: text}, ops {letter: (places, text)}."""

    def __init__(self, atoms: dict, preds: dict, names: dict, ops: dict | None = None):
        self.atoms, self.preds, self.names, self.ops = atoms, preds, names, ops or {}

    def keys(self) -> set:
        return set(self.atoms) | set(self.preds) | set(self.names) | set(self.ops)


def _check_places(key: str, places: int, text: str) -> None:
    found = {int(p) for p in _PLACE.findall(text)}
    if found != set(range(1, places + 1)):
        want = ", ".join("{" + str(i) + "}" for i in range(1, places + 1))
        raise ValueError(f"the text of {key} must mark its {places} place"
                         f"{'s' if places > 1 else ''} as {want}, like "
                         f"'{{1}} loves {{2}}'; it has {text!r}")


def parse_scheme(scheme) -> Scheme:
    """Read a drill's scheme. Raises ValueError naming the first problem: a key that is not a
    sentence letter (P to Z), a predicate letter with its places (F1, L2), a name (a to h, or e0) or an
    operation symbol with its places (a1, h2: a letter a to h and 1 to 3); empty text; a predicate or
    operation letter given twice, or a lower-case letter that is both a name and an operation symbol; a
    text that does not show the places as {1}, {2} ... exactly up to the number of places."""
    if not isinstance(scheme, dict) or not scheme:
        raise ValueError("the scheme must map letters to text")
    atoms, preds, names, ops = {}, {}, {}, {}
    lower = {}                       # lower-case letter -> the key that used it
    for key, text in scheme.items():
        if not isinstance(key, str) or not isinstance(text, str) or not text.strip():
            raise ValueError(f"scheme entry {key!r} must have non-empty text")
        m, o = _PRED_KEY.fullmatch(key), _OP_KEY.fullmatch(key)
        if len(key) == 1 and key in SENTENCE_LETTERS:
            atoms[key] = text
        elif m:
            letter, places = m.group(1), int(m.group(2))
            if letter in preds:
                raise ValueError(f"the predicate letter {letter} is in the scheme twice "
                                 f"({letter}{preds[letter][0]} and {key})")
            _check_places(key, places, text)
            preds[letter] = (places, text)
        elif (len(key) == 1 and key in NAME_LETTERS) or o:
            letter = key[0]
            if letter in lower:
                raise ValueError(f"the letter {letter} is in the scheme twice ({lower[letter]} and {key}): "
                                 "a lower-case letter is a name or an operation symbol, not both")
            lower[letter] = key
            if o and o.group(2) != "0":
                places = int(o.group(2))
                _check_places(key, places, text)
                ops[letter] = (places, text)
            else:
                names[letter] = text
        else:
            raise ValueError(f"scheme key {key!r} is not a sentence letter (P to Z), a predicate letter "
                             "with its number of places (like F1 or L2), a name (a to h) or an "
                             "operation symbol with its number of places (like a1 or h2)")
    return Scheme(atoms, preds, names, ops)


def scheme_rows(scheme: dict) -> list[tuple[str, str]]:
    """(symbol, meaning) for showing a scheme: predicate letters first, then sentence letters, then
    names, then operation symbols, each alphabetical; a predicate or operation shows as its letter
    alone ('L', '{1} loves {2}'; 'a', 'the cousin of {1}')."""
    try:
        s = parse_scheme(scheme)
    except ValueError:
        return sorted((str(k), str(v)) for k, v in (scheme or {}).items())
    return ([(p, text) for p, (_, text) in sorted(s.preds.items())] + sorted(s.atoms.items())
            + sorted(s.names.items()) + [(o, text) for o, (_, text) in sorted(s.ops.items())])


def is_predicate_drill(drill: dict) -> bool:
    """A drill is graded by judge_predicate_symbolization when its scheme has a key that is not a
    sentence letter (a predicate letter, a name or an operation symbol); otherwise (a scheme of sentence
    letters only, whatever the answer says) by the truth-table judge, which answers 'error' to an attempt
    with a quantifier. The content validator rejects a sentence-letters-only scheme whose answer is not
    sentential."""
    scheme = drill.get("scheme")
    return isinstance(scheme, dict) and any(
        not (isinstance(k, str) and len(k) == 1 and k in SENTENCE_LETTERS) for k in scheme)


def judge_drill(text: str, drill: dict) -> tuple[str, str]:
    """Grade an attempt with the judge that fits the drill (see is_predicate_drill)."""
    if is_predicate_drill(drill):
        return judge_predicate_symbolization(text, drill)
    return judge_symbolization(text, drill)


def scheme_problems(f, scheme: Scheme) -> list[str]:
    """What is wrong with the letters of f against the scheme: letters used in two ways, letters not
    in the scheme, predicate letters and operation symbols with the wrong number of terms, a name used
    as an operation symbol or the other way round."""
    try:
        sig = signature(f)
    except SignatureError as err:
        if "name and as an operation" in str(err):
            return [f"{err}: a letter is either a name (no brackets) or an operation symbol (its terms in "
                    "brackets), never both."]
        return [f"{err}: each letter must always have the same number of terms."]
    problems = []
    unknown = [a for a in sig.atoms if a not in scheme.atoms]
    unknown += [p for p, _ in sig.preds if p not in scheme.preds]
    unknown += [a for a in sig.names if a not in scheme.names and a not in scheme.ops]
    for letter in unknown:
        problems.append(f"{letter} is not in the abbreviation scheme.")
    for a in sig.names:
        if a in scheme.ops:
            places, text = scheme.ops[a]
            problems.append(f"{a} is an operation symbol in the scheme ({text}), so it must be followed "
                            f"by its {_terms(places)} in brackets, like {a}({'x' * places}).")
    for p, k in sig.preds:
        if p in scheme.preds and scheme.preds[p][0] != k:
            places, text = scheme.preds[p]
            problems.append(f"In the scheme {p} takes {_terms(places)} ({text}), but your sentence gives "
                            f"it {_terms(k)}.")
    for o, k in sig.ops:
        if o in scheme.ops:
            places, text = scheme.ops[o]
            if places != k:
                problems.append(f"In the scheme {o} takes {_terms(places)} ({text}), but your sentence "
                                f"gives it {_terms(k)}.")
        elif o in scheme.names:
            problems.append(f"{o} is a name in the scheme ({scheme.names[o]}), so it cannot take terms in "
                            "brackets.")
        else:
            problems.append(f"{o} is not in the abbreviation scheme.")
    return problems


def _free_problem(f) -> str | None:
    free = free_variables(f)
    if not free:
        return None
    names = " and ".join([", ".join(free[:-1]), free[-1]] if len(free) > 1 else free)
    verb = "is" if len(free) == 1 else "are"
    return (f"{names} {verb} free in your sentence: no quantifier binds {'it' if len(free) == 1 else 'them'}. "
            "A symbolization must be a sentence, with every variable bound by a quantifier.")


def _prepare(scheme_items: tuple, answer: str, alternatives: tuple):
    scheme = parse_scheme(dict(scheme_items))
    if len(alternatives) > MAX_ALTERNATIVES:
        raise ValueError(f"more than {MAX_ALTERNATIVES} alternatives")
    key = parse(answer)
    alts = [parse(t) for t in alternatives]
    for f in [key] + alts:
        if scheme_problems(f, scheme) or free_variables(f):
            raise ValueError("the stored answer does not fit the scheme")
    return scheme, key, alts


# The parsed scheme, key and alternatives of the drills used lately, so that an attempt does not parse
# them again. Keyed by the drill's id and its whole content: an edited drill is a different entry. A
# drill that cannot be prepared raises and is not stored (at most MAX_ALTERNATIVES + 1 parses, each at
# most MAX_SYMBOLS long, are redone for it).
@functools.lru_cache(maxsize=256)
def _prepare_cached(drill_id, scheme_items: tuple, answer: str, alternatives: tuple):
    return _prepare(scheme_items, answer, alternatives)


def _stored(drill: dict):
    """The scheme, key and alternatives of a predicate drill, checked; ValueError if unusable."""
    alternatives = drill.get("alternatives") or []
    scheme = drill["scheme"]
    if not isinstance(alternatives, (list, tuple)) or not all(isinstance(t, str) for t in alternatives):
        raise ValueError("the alternatives must be a list of text")
    if len(alternatives) > MAX_ALTERNATIVES:      # before any parsing: bounds the work for one drill
        raise ValueError(f"more than {MAX_ALTERNATIVES} alternatives")
    if not isinstance(scheme, dict):
        raise ValueError("the scheme must map letters to text")
    args = (tuple(scheme.items()), drill["answer"], tuple(alternatives))
    try:
        return _prepare_cached(drill.get("id"), *args)
    except TypeError:                              # something in the drill cannot be a cache key
        return _prepare(*args)


def judge_predicate_symbolization(text: str, drill: dict) -> tuple[str, str]:
    """('correct' | 'wrong' | 'unverified' | 'error', message) for an attempted predicate
    symbolization.

    correct: the same sentence as the answer key or one of the listed alternatives, apart from the
    letters of bound variables; or, when the attempt and the key are both monadic (one-place
    predicates, names, sentence letters; no identity), decided exactly to be logically equivalent by
    models.decide_monadic. wrong: a finite model was found in which the attempt and the key get
    different truth values (the message shows it). unverified: neither; no difference was found in the
    small models tried, which is NOT a proof of equivalence, so it is never reported as correct (this
    happens only outside the monadic fragment, or when the exact decision would take too long).
    error: not a sentence over the scheme (not well formed, unknown letter, wrong number of terms,
    free variable), or the stored answer is unusable."""
    try:
        attempt = parse(text)
    except ParseError as err:
        return "error", f"Not a well-formed sentence: {err.message}."
    try:
        scheme, key, alternatives = _stored(drill)
    except (ParseError, ValueError, KeyError, TypeError):
        return "error", STORED_KEY_PROBLEM
    problems = scheme_problems(attempt, scheme)
    if problems:
        return "error", " ".join(problems)
    free = _free_problem(attempt)
    if free:
        return "error", free
    if attempt == key:
        return "correct", "Correct."
    if alpha_equal(attempt, key):
        return "correct", f"Correct: the same sentence as {show(key)}, with other variable letters."
    for alt in alternatives:
        if alpha_equal(attempt, alt):
            return "correct", ("Correct: this is one of the accepted symbolizations (the answer shown "
                               f"for this sentence is {show(key)}).")
    decision = decide_monadic(attempt, key) if is_monadic(attempt) and is_monadic(key) else None
    if decision is not None and decision.verdict == "different":
        return _not_equivalent(decision.info)
    found, coverage = find_difference(attempt, key)
    if found is not None:
        # after "equivalent" this cannot happen (the tests check the two agree); if it ever did, the
        # model shown here has been checked with evaluate(), so it wins
        return _not_equivalent(found)
    if decision is not None and decision.verdict == "equivalent":
        return "correct", (f"Correct: logically equivalent to {show(key)}. The app decided this exactly: "
                           "the two agree in every model, of any size." + EQUIVALENCE_NOTE)
    every = coverage.exhaustive_up_to
    if every == coverage.max_size:
        reach = f"every model with 1 to {every} members was checked"
    elif every:
        reach = (f"every model with 1 to {every} member{'s' if every > 1 else ''} was checked, "
                 "larger ones only in part")
    else:
        reach = "only part of the models was checked"
    return "unverified", (
        "Not verified. The app could not tell your sentence apart from the answer: it found no model in "
        f"which they differ among {coverage.describe()} ({reach}). That is NOT a proof that they are "
        "equivalent: a difference may need a larger universe or a model the app did not try, so the "
        f"app does not mark this answer correct. Compare it with the answer: {show(key)}. The course "
        "also expects a symbolization to follow the English closely.")


def _not_equivalent(found) -> tuple[str, str]:
    tf = lambda v: "true" if v else "false"   # noqa: E731
    return "wrong", (f"Not equivalent. In this model your sentence is {tf(found.a_true)} but the "
                     f"English sentence (as the answer symbolizes it) is {tf(not found.a_true)}:\n"
                     f"{describe_model(found.model)}")


# A conclusion marker: ∴, the word "therefore", or a "/" that is not part of "/\" or "\/".
_MARK = re.compile(r"∴|\btherefore\b|(?<!\\)/(?!\\)", re.IGNORECASE)


def _sentences(part: str) -> list:
    """The comma-separated sentences of part (a comma inside brackets, as in L(x,y), belongs to its
    sentence); an empty place between commas is an error."""
    if not part.strip():
        return []
    out = []
    for field in split_top_level(part, ","):
        if not field.strip():
            raise ParseError("there is an empty place between two commas (or a comma at the start "
                             "or end): every comma must separate two sentences")
        out.append(parse(field))
    return out


def parse_problem(text: str) -> tuple[str, list, object]:
    """Read 'A, B ∴ C' (argument), 'A, B' (set) or 'A' (sentence). Returns (kind, formulas, conclusion).
    The conclusion marker is ∴, the word 'therefore', or a '/' that is not part of '/\\' or '\\/'."""
    text = text.strip()
    marks = list(_MARK.finditer(text))
    if len(marks) > 1:
        raise ParseError("an argument has one conclusion: use only one of ∴, / and 'therefore'")
    if marks:
        premises = _sentences(text[:marks[0].start()])
        return "argument", premises, parse(text[marks[0].end():])
    parts = _sentences(text)
    if not parts:
        raise ParseError("nothing was entered")
    return ("sentence" if len(parts) == 1 else "set"), parts, None


class ProblemTooLarge(ValueError):
    """A typed problem has more sentences or more cells to fill in than the table tool allows."""


def check_problem_size(formulas: list, conclusion, letters: list[str]) -> None:
    """Raise ProblemTooLarge unless the problem has at most MAX_SENTENCES sentences (premises plus
    conclusion) and at most MAX_CELLS cells (rows times the connective occurrences of all sentences)."""
    everything = list(formulas) + ([conclusion] if conclusion is not None else [])
    if len(everything) > MAX_SENTENCES:
        raise ProblemTooLarge(f"That has {len(everything)} sentences: use at most {MAX_SENTENCES} "
                              "(premises and conclusion together)")
    cells = 2 ** len(letters) * sum(len(numbered_occurrences(f)) for f in everything)
    if cells > MAX_CELLS:
        raise ProblemTooLarge(f"That needs {cells} cells to fill in: use at most {MAX_CELLS} "
                              "(fewer or shorter sentences, or fewer sentence letters)")


def ordinal(n: int) -> str:
    """1 -> '1st', 2 -> '2nd', 3 -> '3rd', 11 -> '11th', 21 -> '21st'."""
    if n % 100 in (11, 12, 13):
        return f"{n}th"
    suffix = {1: "st", 2: "nd", 3: "rd"}.get(n % 10, "th")
    return f"{n}{suffix}"


def column_headings(f) -> list[dict]:
    """One entry for each truth-table column of a sentence, in column order (innermost first), each
    with the sentence's own left-to-right place for that connective:
    formula, index, text (the heading as shown: the subformula, followed by its ordinal when another
    column of this sentence would show the same text) and description ('2nd connective in the
    sentence: ∧')."""
    steps = numbered_occurrences(f)
    shown = [show(o.formula) for o in steps]
    out = []
    for o, text in zip(steps, shown):
        place = ordinal(o.index)
        out.append({"formula": o.formula, "index": o.index,
                    "text": f"{text} · {place}" if shown.count(text) > 1 else text,
                    "description": f"{place} connective in the sentence: {main_connective(o.formula)}"})
    return out
