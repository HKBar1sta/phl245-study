"""Generated practice problems for sentential logic.

Everything here is produced by the app, not taken from the lectures: formulas are random, and every
answer is computed with `syntax` and `semantics`. The kinds of mistake used for "not well formed"
strings are the ones the lecturer lists (rules_spec section 2).
"""

from __future__ import annotations

import random

from . import semantics as sem
from .syntax import (AND, ARROWS, BINARY, IFF, IMP, NOT, OR, Atom, Bin, Formula, Not, classify,
                     informal, official, parse, tokenize, try_parse)

LETTER_SETS = ["PQ", "PQR", "PQS", "RST", "PRW", "XYZ", "QRS", "STW", "PQRS", "WXYZ"]


def random_formula(rng: random.Random, letters: str, depth: int, negations: float = 0.3) -> Formula:
    """A random sentential formula of at most the given depth."""
    if depth <= 0 or (depth < 3 and rng.random() < 0.25):
        f: Formula = Atom(rng.choice(letters))
    else:
        op = rng.choice([AND, OR, IMP, IMP, IFF])
        left = random_formula(rng, letters, depth - 1, negations)
        right = random_formula(rng, letters, depth - 1, negations)
        for _ in range(20):                    # no "S ∧ S": the two sides must differ
            if right != left:
                break
            right = random_formula(rng, letters, depth - 1, negations)
        f = Bin(op, left, right)
    if rng.random() < negations and not (isinstance(f, Not) and isinstance(f.sub, Not)):
        f = Not(f)
    return f


def size(f: Formula) -> int:
    """Number of connectives in a formula."""
    if isinstance(f, Not):
        return 1 + size(f.sub)
    if isinstance(f, Bin):
        return 1 + size(f.left) + size(f.right)
    return 0


def _plain(f: Formula) -> bool:
    """No side of a connective repeats the other: rules out 'S ∧ S' style clutter."""
    if isinstance(f, Not):
        return _plain(f.sub)
    if isinstance(f, Bin):
        return f.left != f.right and _plain(f.left) and _plain(f.right)
    return True


def _uses_all(f: Formula, letters: str) -> bool:
    return set(sem.letters_of(f)) == set(letters)


def formula_using(rng: random.Random, letters: str, depth: int) -> Formula:
    """A random formula in which every one of the letters occurs, with at least one connective."""
    for _ in range(500):
        f = random_formula(rng, letters, depth)
        if _uses_all(f, letters) and not isinstance(f, Atom):
            return f
    # fall back to a plain chain
    f = Atom(letters[0])
    for ch in letters[1:]:
        f = Bin(AND, f, Atom(ch))
    return f


# ----------------------------------------------------------------- syntax trainer

def main_connective_index(text: str) -> int | None:
    """Index, among the tokens of a well-formed sentential string, of its main connective.

    None for a single sentence letter.
    """
    f, _ = try_parse(text)
    if f is None:
        raise ValueError("not well formed")
    toks = [val for _kind, val, _pos in tokenize(text)]
    lo, hi = 0, len(toks)
    # strip one outer pair when it wraps the whole string (official notation)
    if toks and toks[0] == "(":
        depth = 0
        for i, t in enumerate(toks):
            depth += t == "("
            depth -= t == ")"
            if depth == 0:
                if i == len(toks) - 1:
                    lo, hi = 1, len(toks) - 1
                break
    depth = 0
    arrow = junction = None
    for i in range(lo, hi):
        t = toks[i]
        if t == "(":
            depth += 1
        elif t == ")":
            depth -= 1
        elif depth == 0 and t in ARROWS:
            arrow = i
        elif depth == 0 and t in (AND, OR):
            junction = i                      # the right-most one wins
    if arrow is not None:
        return arrow
    if junction is not None:
        return junction
    if toks[lo] == NOT:
        return lo
    return None


CONNECTIVE_WORDS = {NOT: "negation ∼ (not)", AND: "conjunction ∧ (and)", OR: "disjunction ∨ (or)",
                    IMP: "conditional → (if … then)", IFF: "biconditional ↔ (if and only if)"}


def describe_connective(text: str, index: int) -> str:
    """Say in words which symbol of text is meant, e.g. 'the conjunction ∧ (and) at position 4'.
    Positions count every symbol of the sentence from the left, brackets and letters included."""
    val = tokenize(text)[index][1]
    return (f"the {CONNECTIVE_WORDS[val]} at position {index + 1} "
            "(counting every symbol from the left, brackets included)")


def _break(rng: random.Random, f: Formula) -> tuple[str, str] | None:
    """A string that looks like f but breaks one notation rule, with the reason."""
    kind = rng.choice(["atom_parens", "neg_parens", "mix", "chain", "unbalanced", "double"])
    text = informal(f)
    if kind == "atom_parens":
        letters = [i for i, ch in enumerate(text) if ch.isalpha()]
        i = rng.choice(letters)
        return text[:i] + "(" + text[i] + ")" + text[i + 1:], "parentheses around a sentence letter"
    if kind == "neg_parens":
        g = Bin(rng.choice(BINARY), Not(f), Atom(rng.choice("PQRS")))
        return informal(g).replace(NOT + _unit_text(f), "(" + NOT + _unit_text(f) + ")", 1), \
            "parentheses around a negation"
    if kind == "mix":
        a, b, c = (Atom(x) for x in rng.sample("PQRSTW", 3))
        ops = [AND, OR]
        rng.shuffle(ops)
        return f"{a.name} {ops[0]} {b.name} {ops[1]} {c.name}", \
            "∧ and ∨ mixed at one level with no parentheses"
    if kind == "chain":
        a, b, c = (Atom(x) for x in rng.sample("PQRSTW", 3))
        o1, o2 = rng.choice(ARROWS), rng.choice(ARROWS)
        return f"{a.name} {o1} {b.name} {o2} {c.name}", \
            "two arrows at one level with no parentheses"
    if kind == "unbalanced":
        text = official(f)
        if ")" not in text:
            return None
        i = text.rindex(")")
        return text[:i] + text[i + 1:], "one more opening parenthesis than closing"
    text = official(f)
    if not text.startswith("("):
        return None
    return "(" + text + ")", "an extra pair of parentheses"


def _unit_text(f: Formula) -> str:
    return f"({informal(f)})" if isinstance(f, Bin) else informal(f)


def syntax_question(rng: random.Random) -> dict:
    """{'text', 'kind', 'reason', 'main'}: a string to classify.

    kind is 'official', 'informal' or 'not well formed'; 'main' is the token index of the main
    connective (None when not well formed or a lone letter); 'reason' explains a not-well-formed one.
    """
    letters = rng.choice(LETTER_SETS)
    want = rng.choice(["official", "informal", "informal", "not well formed", "not well formed"])
    for _ in range(200):
        f = random_formula(rng, letters, rng.choice([2, 2, 3]))
        if isinstance(f, Atom) or not _plain(f) or size(f) > 5:
            continue
        if want == "official":
            text, reason = official(f), ""
        elif want == "informal":
            text, reason = informal(f), ""
        else:
            broken = _break(rng, f)
            if broken is None:
                continue
            text, reason = broken
        kind, parsed, error = classify(text)
        if kind != want:
            continue
        if want == "not well formed":
            return {"text": text, "kind": kind, "reason": reason, "main": None,
                    "detail": error.message if error else ""}
        return {"text": text, "kind": kind, "reason": "", "main": main_connective_index(text),
                "detail": ""}
    raise RuntimeError("could not generate a syntax question")


# ------------------------------------------------------------- truth-table problems

def sentence_problem(rng: random.Random, want: str | None = None) -> Formula:
    """A sentence to classify as tautology, contradiction or contingent."""
    want = want or rng.choice(["tautology", "contradiction", "contingent", "contingent"])
    letters = rng.choice(["PQ", "PQ", "PQR", "RS", "QR"])
    for _ in range(4000):
        f = formula_using(rng, letters, rng.choice([2, 3]))
        if _plain(f) and size(f) <= 6 and sem.classify_sentence(f) == want:
            return f
    return parse({"tautology": "P ∨ ∼P", "contradiction": "P ∧ ∼P"}.get(want, "P → Q"))


def set_problem(rng: random.Random, consistent: bool | None = None) -> list[Formula]:
    """Two or three sentences to test for consistency."""
    consistent = rng.choice([True, False]) if consistent is None else consistent
    letters = rng.choice(["PQ", "PQR", "PQ", "RST"])
    for _ in range(4000):
        n = rng.choice([2, 3])
        fs = [random_formula(rng, letters, 2) for _ in range(n)]
        if any(isinstance(f, Atom) or not _plain(f) or size(f) > 3 for f in fs) or len(set(fs)) < n:
            continue
        if set(sem.letters_of(fs)) != set(letters):
            continue
        if sem.is_consistent(fs) == consistent and \
                all(sem.classify_sentence(f) == "contingent" for f in fs):
            return fs
    return [parse("P → Q"), parse("P"), parse("∼Q")] if not consistent else [parse("P → Q"), parse("P")]


def argument_problem(rng: random.Random, valid: bool | None = None) -> tuple[list[Formula], Formula]:
    """Premises and a conclusion to test for validity."""
    valid = rng.choice([True, False]) if valid is None else valid
    letters = rng.choice(["PQ", "PQR", "PQR", "RST", "PQS"])
    for _ in range(6000):
        n = rng.choice([1, 2, 2, 3])
        premises = [random_formula(rng, letters, 2) for _ in range(n)]
        conclusion = random_formula(rng, letters, rng.choice([1, 2]))
        everything = premises + [conclusion]
        if any(not _plain(f) or size(f) > 3 for f in everything):
            continue
        if sum(isinstance(f, Atom) for f in everything) > 1:     # at most one bare letter
            continue
        if set(sem.letters_of(everything)) != set(letters) or len(set(everything)) < n + 1:
            continue
        if not sem.is_consistent(premises):            # avoid trivially valid arguments
            continue
        if sem.classify_sentence(conclusion) != "contingent":
            continue
        if any(sem.classify_sentence(p) != "contingent" for p in premises):
            continue
        if sem.is_valid(premises, conclusion) == valid:
            return premises, conclusion
    if valid:
        return [parse("P → Q"), parse("P")], parse("Q")
    return [parse("P → Q"), parse("Q")], parse("P")
