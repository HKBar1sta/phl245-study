#!/usr/bin/env python3
"""Check every content file against CONTENT_SCHEMA.md. Exit status 1 on any error.

Checks: structure and field types; unique ids; every formula parses; any quiz option that looks like a
formula parses, and a lone capital letter beside such options is a sentence letter (P to Z); drill answers are sentential and use only their scheme's letters; graded items are certainty 'clear'; every lecture citation names a real video and a timestamp
that starts a paragraph of its transcript (when the transcripts folder is present); textbook
citations name a chapter that exists in sources/parsons.

Predicate drills (a scheme with a predicate letter, a name or an operation symbol): the scheme keys are
well formed; the answer and every alternative are sentences that use exactly the scheme's letters with
its numbers of places; at most MAX_ALTERNATIVES alternatives, none the same as the answer or as another
alternative (apart from the letters of bound variables). When the answer is monadic (one-place
predicates, names, sentence letters; no identity), every alternative must be monadic too and be decided
exactly to be logically equivalent to it (models.decide_monadic). Otherwise the app cannot prove an
alternative, yet it marks a student's sentence that matches one correct, so every such alternative must
be in tools/reviewed_alternatives.json: a list of sha256 keys (review_key: the answer, the alternative,
the scheme's letters with their places) of alternatives an independent reviewer has proved equivalent.
After such a proof, `--mark-reviewed <drill id>` adds the drill's current alternatives (or
`--mark-reviewed-all` those of every drill that is not monadic), then validates as usual. A changed
answer, alternative or scheme letter is a new key, so it must be reviewed again. As a disproof step the
model search is also run, much harder than at grading time (hard_difference: every model of 1 to 4
members, as far as the work cap allows, a random sample at 5, several seeds); a difference it finds is
reported (with the model) instead of the missing review.

That search is slow (about two minutes of processor time for all the content), so a search that found no
difference is remembered in app/.validate_cache.json (a generated file, not shipped, safe to delete; it is
not part of the package because build.sh copies only app/phl245). The key is a hash of the answer, the
alternative, the scheme's letters with their places, every HARD_* setting, the limits of models.py the
search reads (CHUNK_BITS among them) and search_fingerprint(): a hash of the code of everything the search
runs (hard_difference and every function and class of the app it reaches, found from the code itself)
and of the constants that code reads, so any change to the search drops the old results by itself
(SEARCH_VERSION stays in the key for a change the code cannot show). A difference is never stored: it is
searched for again and reported every time. The file may be missing, corrupt or read-only (the searches
then just run). The searches that are not cached run in 2 worker processes (--workers N). `--no-cache`
runs every search and neither reads nor writes the file. The last line of output says how many searches
were run and how many were taken from the cache. The problems found by these searches are listed after
all the others. A drill whose scheme has only sentence letters is a sentential drill, and its answer
must be sentential.

models.json (Unit 9 model and expansion problems, CONTENT_SCHEMA.md): the shape of every problem, ids
unique, every sentence parses and is closed, one number of places per letter, no operation symbol, an
expansion that fits the typing and grading limits, a title and a video citation (checked like any other)
on every lecture item, a level on every app item, and for every app model problem a model with exactly
its 'ud' members (the page tells the student the app checked that one exists), found by search and
checked. A malformed id is reported, never a crash. That each lecture problem's sentences are on the
cited board, in order, is checked by the tests (tests/test_models_content.py).
"""
from __future__ import annotations

import argparse
import ast
import functools
import glob
import hashlib
import inspect
import json
import multiprocessing
import os
import re
import sys
import tempfile
import textwrap
import types

HERE = os.path.dirname(os.path.abspath(__file__))
APP = os.path.dirname(HERE)
sys.path.insert(0, APP)
from phl245.logic import models  # noqa: E402
from phl245.logic.models import (SEED, decide_monadic, describe_model, find_difference,  # noqa: E402
                                  is_monadic, signature)
from phl245.logic.practice import (MAX_ALTERNATIVES, is_predicate_drill, parse_scheme,  # noqa: E402
                                    scheme_problems)
from phl245.logic.syntax import (SENTENCE_LETTERS, ParseError, alpha_equal, free_variables,  # noqa: E402
                                 is_sentential, official, parse, sentence_letters)
from phl245.logic.modeltask import KINDS as MODEL_KINDS, Task, check_model, sentences_problem, targets  # noqa: E402
from phl245.logic.modeltext import MAX_UD as MODEL_MAX_UD  # noqa: E402
from phl245.logic.tfe import MAX_UD as EXPANSION_MAX_UD, typable  # noqa: E402

CONTENT = os.path.join(APP, "phl245", "content")
TRANSCRIPTS = os.path.join(APP, "..", "transcripts", "text")
PARSONS = os.path.join(APP, "..", "sources", "parsons")

errors: list[str] = []

# The offline search for a difference between an alternative and the answer when the drill is not
# monadic (grading cannot prove such an alternative, so it must be searched for much harder here): every
# model that fits the work cap with 1 to HARD_SIZE members, a random sample of HARD_BUDGET models at the
# sizes that do not fit, for each of several seeds.
HARD_SIZE = 5
HARD_BUDGET = 1 << 21
HARD_WORK = 200_000_000
HARD_SEEDS = (SEED, 1, 2)
# Part of every cache key. A change to the search code changes the keys by itself (search_fingerprint);
# bump this only for a change that the code of the search does not show.
SEARCH_VERSION = 1
CACHE_FORMAT = 1
CACHE_PATH = os.path.join(APP, ".validate_cache.json")
WORKERS = 2
# The alternatives on drills that are not monadic whose equivalence to the answer an independent reviewer
# has proved (CONTENT_SCHEMA.md): {"format": 1, "note": ..., "reviewed": {sha256 of review_key: label}}.
# Checked into the project (not shipped: build.sh copies only app/phl245); written only by --mark-reviewed.
REVIEWED_PATH = os.path.join(HERE, "reviewed_alternatives.json")
REVIEWED_FORMAT = 1
REVIEWED_NOTE = ("sha256 keys of (answer, alternative, scheme letters with places) for alternatives on drills "
                 "that are not monadic, each proved equivalent to its answer by an independent reviewer. Add "
                 "with `python3 tools/validate_content.py --mark-reviewed <drill id>` only after that proof; "
                 "see CONTENT_SCHEMA.md.")


def err(where: str, msg: str) -> None:
    errors.append(f"{where}: {msg}")


def load_transcript_index() -> dict[str, set[str]] | None:
    if not os.path.isdir(TRANSCRIPTS):
        return None
    index: dict[str, set[str]] = {}
    for path in glob.glob(os.path.join(TRANSCRIPTS, "*.txt")):
        vid = os.path.basename(path)[:-4].split("_", 3)[3]
        with open(path, encoding="utf-8") as fh:
            index[vid] = set(re.findall(r"^\[(\d\d+:\d\d)\]", fh.read(), flags=re.M))
    return index


def check_common(where: str, item: dict, video_ids: set[str], tindex, graded: bool = False) -> None:
    source, certainty, cite = item.get("source"), item.get("certainty"), item.get("cite")
    if source not in ("lecture", "textbook", "app"):
        err(where, f"bad source {source!r}")
    if certainty not in ("clear", "inferred", "unclear"):
        err(where, f"bad certainty {certainty!r}")
    if source == "app" and certainty != "clear":
        err(where, "an app-written item must be certainty 'clear'")
    if graded and certainty != "clear":
        err(where, "graded items must be certainty 'clear'")
    if not isinstance(cite, list):
        err(where, "cite must be a list")
        return
    if source != "app" and not cite:
        err(where, "a lecture or textbook item needs at least one citation")
    for c in cite:
        if not isinstance(c, dict):
            err(where, f"bad citation {c!r}")
        elif set(c) == {"v", "t"}:
            if c["v"] not in video_ids:
                err(where, f"citation names unknown video {c['v']!r}")
            elif tindex is not None:
                stamps = tindex.get(c["v"])
                if stamps is None:
                    err(where, f"video {c['v']} has no transcript, so it cannot be cited")
                elif c["t"] not in stamps:
                    err(where, f"no transcript paragraph starts at {c['t']} in {c['v']}")
        elif set(c) == {"b"}:
            m = re.fullmatch(r"ch(\d) §(\d+)", c["b"])
            if not m:
                err(where, f"textbook citation {c['b']!r} is not like 'ch2 §8'")
            elif os.path.isdir(PARSONS) and not os.path.exists(os.path.join(PARSONS, f"chap{m.group(1)}.txt")):
                err(where, f"no textbook chapter for {c['b']!r}")
        else:
            err(where, f"bad citation {c!r}")
    if source == "lecture" and cite and not any("v" in c for c in cite if isinstance(c, dict)):
        err(where, "a lecture item must cite a video")
    if source == "textbook" and cite and not any("b" in c for c in cite if isinstance(c, dict)):
        err(where, "a textbook item must cite the textbook")


def need_str(where: str, item: dict, *keys: str) -> None:
    for k in keys:
        if not isinstance(item.get(k), str) or not item[k].strip():
            err(where, f"'{k}' must be non-empty text")


def check_formula(where: str, text) -> object:
    if not isinstance(text, str):
        err(where, f"formula {text!r} is not text")
        return None
    try:
        return parse(text)
    except ParseError as e:
        err(where, f"formula {text!r} does not parse: {e.message}")
        return None


def looks_like_formula(text: str) -> bool:
    """Contains a connective and otherwise only letters, brackets and spaces. A word (two letters
    side by side) or a connective on its own is prose or a symbol name, not a formula."""
    return any(c in text for c in "∼∧∨→↔") and \
        re.fullmatch(r"[A-Za-z()\[\]‹› ∼∧∨→↔]+", text) is not None and \
        re.search(r"[A-Za-z]", text) is not None and re.search(r"[A-Za-z]{2}", text) is None


# Questions about notation offer ill-formed strings on purpose (as the right answer or as distractors).
SYNTAX_PROMPT = re.compile(r"well.formed|notation|informal|official", re.IGNORECASE)


def check_unit(path: str, video_ids: set[str], tindex) -> dict:
    name = os.path.basename(path)
    with open(path, encoding="utf-8") as fh:
        doc = json.load(fh)
    unit = doc.get("unit")
    if name != f"unit{unit}.json":
        err(name, f"'unit' is {unit!r} but the file is {name}")
    need_str(name, doc, "title")
    ids: set[str] = set()

    def new_id(where: str, item: dict) -> None:
        i = item.get("id")
        if not isinstance(i, str) or not i.startswith(f"u{unit}-"):
            err(where, f"id {i!r} must start with 'u{unit}-'")
            return                     # only text ids are remembered: a list or dict cannot be
        if i in ids:
            err(where, f"duplicate id {i}")
        ids.add(i)

    for s in doc.get("sections", []):
        where = f"{name} section {s.get('id')}"
        new_id(where, s)
        need_str(where, s, "heading")
        if not s.get("blocks"):
            err(where, "no blocks")
        for n, b in enumerate(s.get("blocks", []), 1):
            w = f"{where} block {n}"
            check_common(w, b, video_ids, tindex)
            kind = b.get("type")
            if kind == "text":
                need_str(w, b, "text")
            elif kind == "list":
                if not b.get("items") or not all(isinstance(i, str) and i.strip() for i in b["items"]):
                    err(w, "list needs non-empty text items")
            elif kind == "formula":
                if not b.get("formulas"):
                    err(w, "formula block needs formulas")
                for f in b.get("formulas", []):
                    check_formula(w, f)
            elif kind == "table":
                head, rows = b.get("head"), b.get("rows")
                if not head or not rows or any(len(r) != len(head) for r in rows):
                    err(w, "table rows must match the head")
                elif not all(isinstance(c, str) for r in [head] + rows for c in r):
                    err(w, "table cells must be text")
            elif kind == "example":
                need_str(w, b, "prompt", "answer")
                if not isinstance(b.get("steps"), list):
                    err(w, "example needs a steps list")
            else:
                err(w, f"unknown block type {kind!r}")

    for c in doc.get("cards", []):
        where = f"{name} card {c.get('id')}"
        new_id(where, c)
        need_str(where, c, "front", "back")
        check_common(where, c, video_ids, tindex)

    for q in doc.get("quiz", []):
        where = f"{name} question {q.get('id')}"
        new_id(where, q)
        need_str(where, q, "prompt", "explain")
        check_common(where, q, video_ids, tindex, graded=True)
        if q.get("type") == "mc":
            opts = q.get("options")
            if not isinstance(opts, list) or not 2 <= len(opts) <= 5 or len(set(opts)) != len(opts) \
                    or not all(isinstance(o, str) and o.strip() for o in opts):
                err(where, "needs 2 to 5 distinct text options")
            elif not isinstance(q.get("answer"), int) or isinstance(q["answer"], bool) \
                    or not 0 <= q["answer"] < len(opts):
                err(where, "answer must be the index of an option")
            about_syntax = SYNTAX_PROMPT.search(q.get("prompt") or "") is not None
            texts = [o for o in opts if isinstance(o, str)] if isinstance(opts, list) else []
            like = [o for o in texts if looks_like_formula(o)]
            for o in like if not about_syntax else []:
                check_formula(where, o)
            # in a question whose options are formulas, a lone capital letter is a formula too, so it
            # must be a sentence letter: a predicate letter such as H cannot stand alone
            for o in texts if like and not about_syntax else []:
                if re.fullmatch(r"[A-Z]", o.strip()) and o.strip() not in SENTENCE_LETTERS:
                    err(where, f"option {o!r} is a single capital letter that is not a sentence "
                               "letter (P to Z), but the other options are formulas")
        elif q.get("type") == "tf":
            if not isinstance(q.get("answer"), bool):
                err(where, "answer must be true or false")
        else:
            err(where, f"unknown question type {q.get('type')!r}")

    for d in doc.get("drills", []):
        where = f"{name} drill {d.get('id')}"
        new_id(where, d)
        need_str(where, d, "english", "answer", "explain")
        check_common(where, d, video_ids, tindex, graded=True)
        if is_predicate_drill(d):
            check_predicate_drill(where, d)
            continue
        if "alternatives" in d:
            err(where, "'alternatives' are only for predicate drills: a sentential answer is checked by "
                       "truth table, so every equivalent answer is accepted already")
        scheme = d.get("scheme")
        if not isinstance(scheme, dict) or not scheme or \
                not all(isinstance(k, str) and len(k) == 1 and k in "PQRSTUVWXYZ"
                        and isinstance(v, str) and v.strip() for k, v in scheme.items()):
            err(where, "scheme must map sentence letters P-Z to text")
            continue
        f = check_formula(where, d.get("answer"))
        if f is not None:
            if not is_sentential(f):
                err(where, "the answer must be sentential: only sentence letters and connectives, because "
                           "the scheme has only sentence letters (a predicate drill needs a predicate "
                           "letter or a name in its scheme)")
                continue
            extra = set(sentence_letters(f)) - set(scheme)
            if extra:
                err(where, f"answer uses letters not in the scheme: {sorted(extra)}")
            unused = set(scheme) - set(sentence_letters(f))
            if unused:
                err(where, f"scheme letters never used in the answer: {sorted(unused)}")
    return doc


def check_predicate_drill(where: str, d: dict) -> None:
    """A predicate drill: the scheme is well formed; the answer and every alternative parse, are
    sentences (no free variable) and use exactly the scheme's letters with the scheme's numbers of
    places. A monadic answer: every alternative is monadic and decided exactly to be equivalent to it.
    Otherwise: no model search finds a difference between an alternative and the answer."""
    try:
        scheme = parse_scheme(d.get("scheme"))
    except ValueError as e:
        err(where, f"bad scheme: {e}")
        return
    if not scheme.preds and not scheme.names and not scheme.ops:
        # cannot happen through check_unit (such a drill is sentential), but check_predicate_drill may
        # be called on its own
        err(where, "a predicate drill needs a predicate letter or a name in its scheme (a scheme of "
                   "sentence letters only makes a sentential drill)")
    alternatives = d.get("alternatives", [])
    if not isinstance(alternatives, list) or not all(isinstance(a, str) and a.strip() for a in alternatives):
        err(where, "'alternatives' must be a list of formulas")
        alternatives = []
    if len(alternatives) > MAX_ALTERNATIVES:
        err(where, f"{len(alternatives)} alternatives: at most {MAX_ALTERNATIVES} are allowed (list only "
                   "the common equivalent forms)")
        alternatives = alternatives[:MAX_ALTERNATIVES]
    key = None
    earlier = []
    for label_, text in [("answer", d.get("answer"))] + [("alternative", a) for a in alternatives]:
        f = check_formula(where, text)
        if f is None:
            continue
        problems = scheme_problems(f, scheme)
        for p in problems:
            err(where, f"{label_} {text!r}: {p}")
        free = free_variables(f)
        if free:
            err(where, f"{label_} {text!r} is not a sentence: {', '.join(free)} free")
        if problems or free:
            continue
        sig = signature(f)
        used = set(sig.atoms) | {p for p, _ in sig.preds} | set(sig.names) | {o for o, _ in sig.ops}
        unused = scheme.keys() - used
        if unused:
            err(where, f"{label_} {text!r} does not use the scheme letters {sorted(unused)}")
        if label_ == "answer":
            key = f
        elif key is not None:
            if alpha_equal(f, key):
                err(where, f"alternative {text!r} is the answer again (apart from variable letters)")
                continue
            if any(alpha_equal(f, g) for g in earlier):
                err(where, f"alternative {text!r} is listed twice (apart from variable letters)")
                continue
            earlier.append(f)
            if is_monadic(key):
                check_monadic_alternative(where, text, f, key)
                continue
            review = (review_key(f, key, scheme), d.get("id"))
            if searches is not None:         # main() runs them all together, after the cache lookup
                searches.request(where, text, f, key, scheme, review)
                continue
            found = hard_difference(f, key)
            report_difference(where, text, found)
            if found is None:
                report_unreviewed(where, text, review)


def report_unreviewed(where: str, text: str, review) -> None:
    """An alternative on a drill that is not monadic must be in the reviewed list (its equivalence to the
    answer proved by an independent reviewer): the app cannot prove it and grades a match 'correct'."""
    rkey, did = review
    if not reviewed_list().has(rkey):
        err(where, f"alternative {text!r} has not been reviewed: on a drill that is not monadic the app "
                   "cannot prove an alternative equivalent to the answer, yet it marks a student's sentence "
                   "that matches one correct. It needs an independent proof, then add it with "
                   f"`python3 tools/validate_content.py --mark-reviewed {did}` "
                   f"(the list is {os.path.relpath(REVIEWED_PATH, APP)})")


def report_difference(where: str, text: str, found) -> None:
    if found is not None:
        which = "the alternative" if found.a_true else "the answer"
        err(where, f"alternative {text!r} is not equivalent to the answer: in this model only "
                   f"{which} is true: " + describe_model(found.model).replace("\n", "; "))


# -- the cache of searches that found no difference, and the batch that runs the rest

def scheme_signature(scheme) -> tuple:
    """The letters of a drill's scheme with their numbers of places (not the texts)."""
    return (tuple(sorted(scheme.atoms)),
            tuple(sorted((k, v[0]) for k, v in scheme.preds.items())),
            tuple(sorted(scheme.names)),
            tuple(sorted((k, v[0]) for k, v in scheme.ops.items())))


def search_key(f, key, scheme) -> str:
    """sha256 of the canonical text of everything that decides what hard_difference(f, key) returns:
    the two sentences, the scheme's letters, every HARD_* setting, the limits of models.py the search
    reads (CHUNK_BITS among them, read when the key is made) and search_fingerprint(), a hash of the
    search code itself, so that a change to the search drops the old results without anyone having to
    remember to bump SEARCH_VERSION."""
    canon = json.dumps([
        SEARCH_VERSION, official(key), official(f), repr(scheme_signature(scheme)),
        repr(signature([f, key])),
        HARD_SIZE, HARD_BUDGET, HARD_WORK, list(HARD_SEEDS),
        models.MAX_CHOICES, models.MAX_MASK_BITS, models._OVERHEAD, models.RECHECK_WORK, models.CHUNK_BITS,
        search_fingerprint(),
    ], ensure_ascii=True, separators=(",", ":"))
    return hashlib.sha256(canon.encode("ascii")).hexdigest()


def _code_of(obj) -> str:
    """The code of a function or class as its syntax tree, without docstrings (comments and layout are
    not in the tree): what it does, not how it is written down."""
    tree = ast.parse(textwrap.dedent(inspect.getsource(obj)))
    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) and node.body and \
                isinstance(node.body[0], ast.Expr) and isinstance(node.body[0].value, ast.Constant) and \
                isinstance(node.body[0].value.value, str):
            node.body = node.body[1:] or [ast.Pass()]
    return ast.dump(tree, annotate_fields=False)


def _module_globals(obj) -> dict:
    return vars(sys.modules[obj.__module__])


def _module_label(module: str) -> str:
    """The module's name, the same whether this file runs as a script or is imported by the tests."""
    return "validate_content" if module == "__main__" or module.endswith("validate_content") else module


def _ours(value) -> bool:
    if not isinstance(value, (types.FunctionType, type)):
        return False
    module = getattr(value, "__module__", "") or ""
    return module.split(".")[0] == "phl245" or _module_label(module) == "validate_content"


def search_parts() -> tuple[list, dict]:
    """Everything the offline search can run, found from its code: hard_difference and every function
    or class of this app (phl245 or this file) that it reaches through a global name, transitively (so
    models.find_difference, the batch evaluator, evaluate() of the re-check, signature() ...), and the
    module-level constants that code reads ("module.NAME" -> repr). Returns (the parts in a fixed order,
    the constants)."""
    todo, seen, constants = [hard_difference], {}, {}
    while todo:
        obj = todo.pop()
        ident = f"{_module_label(obj.__module__)}.{obj.__qualname__}"
        if ident in seen:
            continue
        seen[ident] = obj
        scope = _module_globals(obj)
        for node in ast.walk(ast.parse(textwrap.dedent(inspect.getsource(obj)))):
            if isinstance(node, ast.Name):
                owner, name = scope, node.id
            elif isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) and \
                    isinstance(scope.get(node.value.id), types.ModuleType) and \
                    scope[node.value.id].__name__.startswith("phl245"):
                owner, name = vars(scope[node.value.id]), node.attr
            else:
                continue
            if name not in owner:
                continue                   # a local variable or a builtin
            value = owner[name]
            if _ours(value):
                todo.append(value)
            elif isinstance(value, (bool, int, float, str, bytes, tuple, frozenset)):
                constants[f"{_module_label(owner.get('__name__', '?'))}.{name}"] = repr(value)
    return [seen[k] for k in sorted(seen)], constants


@functools.lru_cache(maxsize=1)
def search_fingerprint() -> str:
    """sha256 of the code of search_parts() (each without its docstrings), the constants they read
    and the Python version (the search uses random.Random). Worked out once per run."""
    parts, constants = search_parts()
    text = "\n".join(f"{_module_label(p.__module__)}.{p.__qualname__}\n{_code_of(p)}" for p in parts)
    text += "\n" + json.dumps(constants, sort_keys=True) + "\n" + repr(tuple(sys.version_info[:2]))
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def review_key(f, key, scheme) -> str:
    """sha256 of the canonical text of what a reviewer proved: the answer, the alternative (each in
    official notation) and the scheme's letters with their places (not their texts)."""
    canon = json.dumps(["reviewed alternative", official(key), official(f), repr(scheme_signature(scheme))],
                       ensure_ascii=True, separators=(",", ":"))
    return hashlib.sha256(canon.encode("ascii")).hexdigest()


class ReviewedList:
    """tools/reviewed_alternatives.json. A missing file is an empty list; a file that cannot be read or
    has the wrong format is an error (`problem`), and the list is then empty, so every alternative it
    should have covered is reported too."""

    def __init__(self, path: str):
        self.path = path
        self.entries: dict[str, str] = {}
        self.problem: str | None = None
        try:
            with open(path, encoding="utf-8") as fh:
                doc = json.load(fh)
            found = doc["reviewed"]
            if doc.get("format") != REVIEWED_FORMAT or not isinstance(found, dict) or not all(
                    isinstance(k, str) and re.fullmatch(r"[0-9a-f]{64}", k) and isinstance(v, str)
                    for k, v in found.items()):
                raise ValueError("unexpected format")
            self.entries = dict(found)
        except FileNotFoundError:
            pass
        except (OSError, ValueError, KeyError, TypeError, AttributeError) as e:
            self.problem = f"{path} cannot be used ({type(e).__name__}: {e})"

    def has(self, key: str) -> bool:
        return key in self.entries

    def save(self) -> None:
        """Write the list (sorted, atomically). OSError if it cannot be written."""
        fd, tmp = tempfile.mkstemp(prefix=".reviewed.", suffix=".tmp", dir=os.path.dirname(self.path))
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as fh:
                json.dump({"format": REVIEWED_FORMAT, "note": REVIEWED_NOTE,
                           "reviewed": dict(sorted(self.entries.items()))}, fh, indent=1, ensure_ascii=False)
                fh.write("\n")
            os.chmod(tmp, 0o640)
            os.replace(tmp, self.path)
        except BaseException:
            try:
                os.unlink(tmp)
            except OSError:
                pass
            raise


_reviewed: ReviewedList | None = None


def reviewed_list() -> ReviewedList:
    """The reviewed list at REVIEWED_PATH, read once (again if the path changes); a problem reading it
    is reported as an error the first time."""
    global _reviewed
    if _reviewed is None or _reviewed.path != REVIEWED_PATH:
        _reviewed = ReviewedList(REVIEWED_PATH)
        if _reviewed.problem:
            err("reviewed list", _reviewed.problem)
    return _reviewed


def drill_alternatives_to_review(d: dict) -> list:
    """(review key, label) of each alternative of a predicate drill whose answer is not monadic and that
    the validator would otherwise accept as a sentence over the scheme (not the answer again). Empty
    for any other drill."""
    try:
        scheme = parse_scheme(d.get("scheme"))
        key = parse(d.get("answer"))
    except (ValueError, TypeError, AttributeError):
        return []
    if scheme_problems(key, scheme) or free_variables(key) or is_monadic(key):
        return []
    alternatives = d.get("alternatives", [])
    out = []
    for text in alternatives[:MAX_ALTERNATIVES] if isinstance(alternatives, list) else []:
        try:
            f = parse(text)
        except (ParseError, TypeError, AttributeError):
            continue
        if scheme_problems(f, scheme) or free_variables(f) or alpha_equal(f, key):
            continue
        out.append((review_key(f, key, scheme), f"{d.get('id')}: {text}"[:200]))
    return out


def mark_reviewed(ids: list, everything: bool) -> int:
    """--mark-reviewed / --mark-reviewed-all: add the current alternatives of the named drills (or of
    every drill) whose answer is not monadic to the reviewed list. Returns an exit status (2: a named
    drill does not exist, or the list cannot be read or written; nothing is written then)."""
    reviewed = ReviewedList(REVIEWED_PATH)
    if reviewed.problem:
        print("error: " + reviewed.problem)
        return 2
    wanted, found, added, drills = set(ids), set(), 0, 0
    for path in sorted(glob.glob(os.path.join(CONTENT, "unit*.json"))):
        try:
            with open(path, encoding="utf-8") as fh:
                doc = json.load(fh)
        except (OSError, ValueError) as e:
            print(f"error: cannot read {os.path.basename(path)}: {e}")
            return 2
        for d in doc.get("drills", []) if isinstance(doc, dict) else []:
            if not isinstance(d, dict) or not is_predicate_drill(d):
                continue
            did = d.get("id")
            if not everything and not (isinstance(did, str) and did in wanted):
                continue
            if isinstance(did, str):
                found.add(did)
            pairs = drill_alternatives_to_review(d)
            drills += bool(pairs)
            for rkey, label_ in pairs:
                if rkey not in reviewed.entries:
                    reviewed.entries[rkey] = label_
                    added += 1
    missing = sorted(wanted - found)
    if missing:
        print("error: no predicate drill with the id " + ", ".join(missing) + "; nothing was marked")
        return 2
    try:
        reviewed.save()
    except OSError as e:
        print(f"error: {REVIEWED_PATH} not saved: {e}")
        return 2
    print(f"marked as reviewed: {added} new alternative(s) of {drills} drill(s) that are not monadic "
          f"({len(reviewed.entries)} in {os.path.relpath(REVIEWED_PATH, APP)})")
    return 0


class SearchCache:
    """A JSON file of searches that found no difference: {"format": 1, "no_difference": {sha256: label}}.
    A missing, unreadable, corrupt or wrong-format file is an empty cache; a file that cannot be written
    is ignored (the searches are simply run again next time). Written atomically (temporary file in the
    same folder, then os.replace). Only 'no difference found' is ever stored."""

    def __init__(self, path: str | None):
        self.path = path
        self.entries: dict[str, str] = {}
        self.used: set[str] = set()
        self.dirty = False
        self.problem: str | None = None
        if path is None:
            return
        try:
            with open(path, encoding="utf-8") as fh:
                doc = json.load(fh)
            found = doc["no_difference"]
            if doc.get("format") != CACHE_FORMAT or not isinstance(found, dict) or \
                    not all(isinstance(k, str) and isinstance(v, str) for k, v in found.items()):
                raise ValueError("unexpected format")
            self.entries = dict(found)
        except FileNotFoundError:
            pass
        except (OSError, ValueError, KeyError, TypeError, AttributeError) as e:
            self.problem = f"cache {path} ignored ({type(e).__name__})"

    def has(self, key: str) -> bool:
        if key in self.entries:
            self.used.add(key)
            return True
        return False

    def add(self, key: str, label: str) -> None:
        if self.path is not None:
            self.entries[key] = label
            self.used.add(key)
            self.dirty = True

    def save(self, prune: bool) -> None:
        """Write the file if anything changed. With prune, entries not used in this run are dropped
        (only for a run that covered all the content)."""
        if self.path is None:
            return
        if prune and set(self.entries) - self.used:
            self.entries = {k: v for k, v in self.entries.items() if k in self.used}
            self.dirty = True
        if not self.dirty:
            return
        tmp = None
        try:
            fd, tmp = tempfile.mkstemp(prefix=".validate_cache.", suffix=".tmp", dir=os.path.dirname(self.path))
            with os.fdopen(fd, "w", encoding="utf-8") as fh:
                json.dump({"format": CACHE_FORMAT, "search_version": SEARCH_VERSION,
                           "no_difference": dict(sorted(self.entries.items()))}, fh, indent=0)
                fh.write("\n")
            os.chmod(tmp, 0o640)
            os.replace(tmp, self.path)
            tmp = None
        except OSError as e:
            self.problem = f"cache {self.path} not saved ({type(e).__name__}: {e})"
        finally:
            if tmp is not None:
                try:
                    os.unlink(tmp)
                except OSError:
                    pass


def _search_job(job):
    """One uncached search, in a worker or in this process: (key, found)."""
    key, f, answer = job
    return key, hard_difference(f, answer)


class Searches:
    """The hard searches of a validation run: collected while the content is checked, then answered
    from the cache or run (in a pool of `workers` processes when there are several to run), and any
    difference reported in the order the alternatives were met."""

    def __init__(self, cache: SearchCache, workers: int = WORKERS):
        self.cache, self.workers = cache, workers
        self.waiting: list = []            # (where, text, cache key, review) in the order met
        self.todo: dict = {}               # cache key -> (f, answer), only what the cache does not have
        self.ran = self.cached = 0

    def request(self, where: str, text: str, f, answer, scheme, review=None) -> None:
        """review: (review_key, drill id) when the alternative must also be in the reviewed list."""
        key = search_key(f, answer, scheme)
        self.waiting.append((where, text, key, review))
        if key not in self.todo and not self.cache.has(key):
            self.todo[key] = (f, answer)

    def run(self) -> None:
        jobs = [(k, f, a) for k, (f, a) in self.todo.items()]
        results = dict(self._map(jobs))
        self.ran = len(jobs)
        self.cached = len({k for _, _, k, _ in self.waiting}) - self.ran
        for where, text, key, review in self.waiting:
            found = results.get(key)       # not run: taken from the cache, no difference found before
            if key in results and found is None:
                self.cache.add(key, f"{where}: {text}"[:200])
            report_difference(where, text, found)
            if found is None and review is not None:
                report_unreviewed(where, text, review)

    def _map(self, jobs: list):
        if self.workers > 1 and len(jobs) > 1 and "fork" in multiprocessing.get_all_start_methods():
            try:
                with multiprocessing.get_context("fork").Pool(min(self.workers, len(jobs))) as pool:
                    return pool.map(_search_job, jobs, chunksize=1)
            except (OSError, RuntimeError, ValueError) as e:
                print(f"note: could not use a process pool ({e}); searching one at a time")
        return [_search_job(j) for j in jobs]


searches: Searches | None = None


def hard_difference(f, key):
    """A model where f and key differ, found by the offline search described at HARD_SIZE, or None."""
    for seed in HARD_SEEDS:
        found, _ = find_difference(f, key, max_size=HARD_SIZE, budget=HARD_BUDGET, work=HARD_WORK,
                                   seed=seed)
        if found is not None:
            return found
    return None


def check_monadic_alternative(where: str, text: str, f, key) -> None:
    """An alternative to a monadic answer must be decided exactly to be equivalent to it."""
    if not is_monadic(f):
        err(where, f"alternative {text!r} is not monadic (it has identity or a predicate of two or more "
                   "places), so it cannot be checked exactly against the monadic answer")
        return
    decision = decide_monadic(f, key)
    if decision.verdict == "different":
        found = decision.info
        which = "the alternative" if found.a_true else "the answer"
        err(where, f"alternative {text!r} is not equivalent to the answer: in this model only "
                   f"{which} is true: " + describe_model(found.model).replace("\n", "; "))
    elif decision.verdict != "equivalent":
        err(where, f"alternative {text!r} could not be decided exactly against the answer "
                   f"({decision.info.get('reason', 'too big')}): shorten it or leave it out")


MODEL_KEYS = {"id", "group", "kind", "premises", "conclusion", "sentences", "ud", "source", "title",
              "cite", "note", "level"}


def check_models(path: str, video_ids: set[str], tindex) -> list:
    """Check models.json (see CONTENT_SCHEMA.md). Returns the problems list (empty if unreadable)."""
    name = os.path.basename(path)
    with open(path, encoding="utf-8") as fh:
        doc = json.load(fh)
    if not isinstance(doc, dict) or not isinstance(doc.get("problems"), list) or not doc["problems"]:
        err(name, "must be an object with a non-empty 'problems' list")
        return []
    ids: set[str] = set()
    for n, p in enumerate(doc["problems"], 1):
        where = f"{name} problem {n}"
        if not isinstance(p, dict):
            err(where, "must be an object")
            continue
        pid = p.get("id")
        where = f"{name} problem {pid!r}"
        if not isinstance(pid, str) or not pid.startswith("mdl-"):
            err(where, "id must be text starting with 'mdl-'")
        elif pid in ids:
            err(where, "duplicate id")
        else:
            ids.add(pid)
        extra = set(p) - MODEL_KEYS
        if extra:
            err(where, f"unknown fields {sorted(extra)}")
        need_str(where, p, "group")
        kind = p.get("kind")
        if kind not in MODEL_KINDS:
            err(where, f"kind must be one of {', '.join(MODEL_KINDS)}, not {kind!r}")
            continue
        source = p.get("source")
        if source == "lecture":
            need_str(where, p, "title")
            if not isinstance(p.get("cite"), list) or not p["cite"]:
                err(where, "a lecture problem needs a 'cite' list naming the video and timestamp")
            else:
                check_common(where, {**p, "certainty": "clear"}, video_ids, tindex)
            if "level" in p:
                err(where, "'level' is only for app problems")
        elif source == "app":
            if p.get("level") not in (1, 2, 3):
                err(where, "an app problem needs 'level' 1, 2 or 3")
            if "cite" in p and not isinstance(p["cite"], list):
                err(where, "cite must be a list")
            if kind != "expansion" and p.get("ud") is None:          # absent or null (gate 3j, finding 5)
                err(where, "an app model problem needs 'ud', the size at which its model was verified")
        else:
            err(where, f"source must be 'lecture' or 'app', not {source!r}")
        if kind == "invalid":
            if "sentences" in p:
                err(where, "an 'invalid' problem has premises and a conclusion, not 'sentences'")
            premises = p.get("premises")
            if not isinstance(premises, list):
                err(where, "'premises' must be a list (it may be empty)")
                premises = []
            texts = premises + [p.get("conclusion")]
        else:
            if "premises" in p or "conclusion" in p:
                err(where, f"a '{kind}' problem has 'sentences', not premises and a conclusion")
            texts = p.get("sentences")
            if not isinstance(texts, list) or not texts:
                err(where, "'sentences' must be a non-empty list")
                texts = []
        ud = p.get("ud")
        top = EXPANSION_MAX_UD if kind == "expansion" else MODEL_MAX_UD
        if kind == "expansion" and ud is None:
            err(where, "an expansion problem needs 'ud', the number of members to expand over")
        elif ud is not None and (isinstance(ud, bool) or not isinstance(ud, int) or not 1 <= ud <= top):
            err(where, f"'ud' must be a whole number from 1 to {top}")
            ud = None
        formulas = [check_formula(where, t) for t in texts]
        if any(f is None for f in formulas) or not formulas:
            continue
        why = sentences_problem(formulas)
        if why:
            err(where, why)
            continue
        if kind == "expansion" and isinstance(ud, int):
            for f, t in zip(formulas, texts):
                reason = typable(f, ud)
                if reason:
                    err(where, f"{t!r} cannot be an expansion task: {reason}")
        elif source == "app" and isinstance(ud, int):
            task = Task(kind, tuple(formulas[:-1]), formulas[-1], ud) if kind == "invalid" else \
                Task(kind, tuple(formulas), None, ud)
            why = exact_size_problem(task)
            if why:
                err(where, why)
    return doc["problems"]


def exact_size_problem(task) -> str | None:
    """The Models page tells the student that the app checked that a model with `ud` members exists for
    an app problem: find one with exactly that many (the search of models.find_difference at that size
    only, with each of HARD_SEEDS), and check it with check_model. Why not, or None."""
    target, contrast, _want = targets(task)
    coverage = None
    for seed in HARD_SEEDS:
        try:
            found, coverage = find_difference(target, contrast, min_size=task.ud, max_size=task.ud, seed=seed)
        except models.TooDeepError:
            return ("the sentences are nested too deeply for the model search, so the app cannot check that "
                    "a model of the stated size exists: use shallower sentences")
        if found is not None and found.model.size == task.ud and check_model(task, found.model).ok:
            return None
        if coverage.exhaustive_up_to or (coverage.sizes and coverage.sizes[0].exhaustive):
            break                          # every model of that size was tried: no other seed helps
    members = f"{task.ud} member{'s' if task.ud != 1 else ''}"
    return (f"no model with exactly {members} that does what the task asks was found (searched "
            f"{coverage.describe()}), but the page says the app checked that a model with {members} "
            "exists: fix 'ud' or the sentences")


def main(argv=()) -> int:
    global searches
    parser = argparse.ArgumentParser(description="Check every content file against CONTENT_SCHEMA.md.")
    parser.add_argument("--no-cache", action="store_true",
                        help="ignore and leave alone the cache of searches (app/.validate_cache.json) "
                             "and run every search")
    parser.add_argument("--workers", type=int, default=WORKERS, metavar="N",
                        help=f"processes for the searches that are not cached (default {WORKERS}; 1 = none)")
    parser.add_argument("--mark-reviewed", action="append", default=[], metavar="DRILL_ID",
                        help="after an independent proof that they are equivalent to the answer, add the "
                             "current alternatives of this drill (not monadic) to "
                             "tools/reviewed_alternatives.json, then validate (may be given more than once)")
    parser.add_argument("--mark-reviewed-all", action="store_true",
                        help="the same for every drill that is not monadic")
    args = parser.parse_args(list(argv))
    global _reviewed
    _reviewed = None                        # read the list afresh (and report any problem with it)
    if args.mark_reviewed or args.mark_reviewed_all:
        status = mark_reviewed(args.mark_reviewed, args.mark_reviewed_all)
        if status:
            return status
        _reviewed = None
    cache = SearchCache(None if args.no_cache else CACHE_PATH)
    if cache.problem:
        print("note: " + cache.problem)
    searches = Searches(cache, max(1, args.workers))
    try:
        files, complete = run_checks()
        searches.run()
        done = searches
    finally:
        searches = None
    cache.save(prune=complete)
    if cache.problem and not cache.problem.startswith("cache " + CACHE_PATH + " ignored"):
        print("note: " + cache.problem)
    tally = f"model searches: {done.ran} run, {done.cached} taken from cache" + \
        (" (cache off)" if args.no_cache else "")
    if errors:
        print(f"\n{len(errors)} problem(s):")
        for e in errors:
            print("  " + e)
        print(tally)
        return 1
    print(f"content ok ({len(files)} unit files); {tally}")
    return 0


def run_checks() -> tuple[list, bool]:
    """Check videos, every unit file and models.json. Returns (the unit files, whether every one was
    read)."""
    with open(os.path.join(CONTENT, "videos.json"), encoding="utf-8") as fh:
        videos = json.load(fh)
    video_ids = {v["id"] for v in videos} | {v["alt_id"] for v in videos if "alt_id" in v}
    tindex = load_transcript_index()
    if tindex is None:
        print("note: transcripts folder not found; timestamps were not checked")
    files = sorted(glob.glob(os.path.join(CONTENT, "unit*.json")))
    complete = True
    for path in files:
        try:
            doc = check_unit(path, video_ids, tindex)
        except (ValueError, OSError) as e:
            err(os.path.basename(path), f"cannot read: {e}")
            complete = False
            continue
        print(f"{os.path.basename(path)}: {len(doc.get('sections', []))} sections, "
              f"{len(doc.get('cards', []))} cards, {len(doc.get('quiz', []))} questions, "
              f"{len(doc.get('drills', []))} drills")
    models_path = os.path.join(CONTENT, "models.json")
    if os.path.exists(models_path):
        try:
            problems = check_models(models_path, video_ids, tindex)
        except (ValueError, OSError) as e:
            err("models.json", f"cannot read: {e}")
            problems = []
        print(f"models.json: {len(problems)} problems")
    return files, complete


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
