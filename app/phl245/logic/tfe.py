"""Truth-functional expansion over a finite universe (Unit 9), and grading a student's expansion. No GTK.

The lecturer's rules [OCbafT5WnJ8 05:29 to 17:25; RD8B0F7Muzc 00:04 to 03:27; research/unit9.md R2]:
over the universe {0, 1, ..., n-1} a universal becomes a conjunction and an existential a disjunction of
its instances, one per member in the order 0, 1, 2 ...; an instance is the quantifier's body with the
numeral of the member put for every free occurrence of the bound variable (an inner quantifier on the
same variable keeps its own); only the quantifier's scope is expanded, everything outside it stays as
it is; quantifiers are expanded one at a time from the outside in, and many-place predicates work the
same way. The numerals are the names of the members, written straight after the predicate letter: F0,
G(01). The lecturer calls this notation "technically not well formed" and uses it anyway [OCbafT5WnJ8
07:04]; the parser reads it with parse(text, numerals=True).

The app's expansion is laid out as on the boards (research/frames/OCbafT5WnJ8.md sections 2 to 7,
RD8B0F7Muzc.md boards 1 to 5, 2x3kfHOYGWg.md, -b-gkmfDBHU.md): every instance that is itself a binary
sentence has its own brackets, and the instances stand side by side joined by ∧ or ∨ with no further
brackets ((F0 → G0) ∧ (F1 → G1) ∧ (F2 → G2)); an expanded quantifier is bracketed as a whole where it
is one side of ∧ or ∨ or comes after ∼ (∼((F0 ↔ G0) ∧ (F1 ↔ G1))), and stands bare as one side of
an arrow (F0 ∨ F1 → ∼(...); L(00) ∨ L(11) → (G0 → H0) ∧ (G1 → H1)), as the informal notation allows.
Every line of those boards comes out character for character, apart from spaces (tests/test_tfe.py).

A vacuous quantifier (its variable does not occur in its body) is expanded by the same mechanical rule,
so ∀xP over {0, 1} becomes P ∧ P. The lectures do not discuss this case; the result is equivalent to P,
and grading is by equivalence, so P is accepted too.

Grading. Once expanded, a sentence is truth-functional: its atomic parts are the instances F0, G(01),
sentence letters, atoms with name letters (Fa), and identities. Two expansions are compared in every model
with the stated number of members that can tell them apart (compare): each name letter denotes some member
(every choice is tried) and each numeral its own member, so Fa and F1 are the same atomic part when a
denotes 1, and an identity is true or false by what its two sides denote (0=0 is true, 0=1 false, a=1
true just when a denotes 1); for each choice the truth table over the remaining atomic parts is checked.
A difference is reported only with such a model, so a correct expansion is never marked wrong. A
student's expansion must also contain no quantifier and no variable. The atomic parts of one choice are
capped (MAX_ATOMS) and so is the whole comparison (MAX_WORK); past either the grader says it cannot
grade the answer ('too_big'), never that it is wrong.
"""

from __future__ import annotations

import itertools
from typing import NamedTuple

from .models import Model, SignatureError, _repeat, signature
from .syntax import (ALL, AND, ARROWS, IMP, NOT, OR, Atom, Bin, Eq, Formula, Name, Not, Op, ParseError,
                     Pred, Quant, Var, free_variables, parse, show, subformulas, symbol_count, MAX_SYMBOLS)

MAX_ATOMS = 12             # most atomic parts compared by truth table: 2^12 = 4,096 rows
MAX_NODES = 4000           # most nodes an expansion may have before it is refused
MAX_UD = 3                 # largest universe for an expansion task (the lectures expand to 2 or 3)


class ExpansionTooLarge(ValueError):
    """The expansion would be too long to work with (more than MAX_NODES parts)."""


# ------------------------------------------------------------------ substitution

def _term(t, env: dict):
    if isinstance(t, Var):
        if t.name in env:
            return env[t.name]
        raise ValueError(f"the variable {t.name} is free: only sentences can be expanded")
    if isinstance(t, Op):
        return Op(t.name, tuple(_term(s, env) for s in t.args))
    return t


def _subst_term(t, var: str, name: Name):
    if isinstance(t, Var):
        return name if t.name == var else t
    if isinstance(t, Op):
        return Op(t.name, tuple(_subst_term(s, var, name) for s in t.args))
    return t


def instantiate(f: Formula, var: str, member: int) -> Formula:
    """f with the numeral of `member` put for every free occurrence of the variable (an inner
    quantifier on the same variable keeps its own occurrences)."""
    name = Name(str(member))
    if isinstance(f, Atom):
        return f
    if isinstance(f, Pred):
        return Pred(f.name, tuple(_subst_term(t, var, name) for t in f.args))
    if isinstance(f, Eq):
        return Eq(_subst_term(f.left, var, name), _subst_term(f.right, var, name))
    if isinstance(f, Not):
        return Not(instantiate(f.sub, var, member))
    if isinstance(f, Bin):
        return Bin(f.op, instantiate(f.left, var, member), instantiate(f.right, var, member))
    if f.var == var:
        return f
    return Quant(f.q, f.var, instantiate(f.sub, var, member))


def with_numerals(model: Model) -> Model:
    """The model with the numerals 0 ... n-1 added as names of the members, so that an instance or an
    expansion (F0, G(01)) can be evaluated in it."""
    names = dict(model.names)
    names.update({str(d): d for d in range(model.size)})
    return Model(model.size, dict(model.preds), dict(model.atoms), names, dict(model.ops))


# ------------------------------------------------------------------ expansion

def expansion_nodes(f: Formula, size: int) -> int:
    """How many nodes the expansion of f over `size` members has (without building it)."""
    if isinstance(f, Not):
        return 1 + expansion_nodes(f.sub, size)
    if isinstance(f, Bin):
        return 1 + expansion_nodes(f.left, size) + expansion_nodes(f.right, size)
    if isinstance(f, Quant):
        return size * expansion_nodes(f.sub, size) + size - 1
    return 1


class _Part(NamedTuple):
    formula: Formula
    text: str
    kind: str          # 'unit' (atomic or negation), 'arrow', 'junction' (∧ or ∨ of the original),
    #                    'run' (an expanded quantifier with two or more instances)
    op: str | None


def _unit(p: _Part) -> str:
    return p.text if p.kind == "unit" else f"({p.text})"


def _subst_env(f: Formula, env: dict) -> Formula:
    """f with each free variable that env gives a name replaced by that name."""
    if isinstance(f, Atom):
        return f
    if isinstance(f, Pred):
        return Pred(f.name, tuple(_env_term(t, env) for t in f.args))
    if isinstance(f, Eq):
        return Eq(_env_term(f.left, env), _env_term(f.right, env))
    if isinstance(f, Not):
        return Not(_subst_env(f.sub, env))
    if isinstance(f, Bin):
        return Bin(f.op, _subst_env(f.left, env), _subst_env(f.right, env))
    return Quant(f.q, f.var, _subst_env(f.sub, {k: v for k, v in env.items() if k != f.var}))


def _env_term(t, env: dict):
    if isinstance(t, Var):
        return env.get(t.name, t)
    if isinstance(t, Op):
        return Op(t.name, tuple(_env_term(s, env) for s in t.args))
    return t


def _expand(f: Formula, size: int, env: dict, only: set | None = None) -> _Part:
    """The expansion of f (its free variables named by env). With `only` (a set of ids of quantifier
    nodes of f), only those quantifiers are expanded; the others stay, with the numerals put in."""
    if isinstance(f, (Atom, Pred, Eq)):
        if isinstance(f, Pred):
            g = Pred(f.name, tuple(_term(t, env) for t in f.args))
        elif isinstance(f, Eq):
            g = Eq(_term(f.left, env), _term(f.right, env))
        else:
            g = f
        return _Part(g, show(g), "unit", None)
    if isinstance(f, Not):
        p = _expand(f.sub, size, env, only)
        return _Part(Not(p.formula), NOT + _unit(p), "unit", None)
    if isinstance(f, Bin):
        a, b = _expand(f.left, size, env, only), _expand(f.right, size, env, only)
        if f.op in ARROWS:
            side = lambda p: f"({p.text})" if p.kind == "arrow" else p.text   # noqa: E731
            return _Part(Bin(f.op, a.formula, b.formula), f"{side(a)} {f.op} {side(b)}", "arrow", None)
        left = a.text if a.kind == "junction" and a.op == f.op else _unit(a)
        return _Part(Bin(f.op, a.formula, b.formula), f"{left} {f.op} {_unit(b)}", "junction", f.op)
    if isinstance(f, Quant):
        if only is not None and id(f) not in only:
            g = _subst_env(f, env)
            return _Part(g, show(g), "unit", None)
        parts = [_expand(f.sub, size, {**env, f.var: Name(str(d))}, only) for d in range(size)]
        if len(parts) == 1:
            return parts[0]
        op = AND if f.q == ALL else OR
        g = parts[0].formula
        for p in parts[1:]:
            g = Bin(op, g, p.formula)
        return _Part(g, f" {op} ".join(_unit(p) for p in parts), "run", op)
    raise ValueError(f"not a formula: {f!r}")


def quantifier_depth(f: Formula) -> int:
    """How deeply quantifiers are nested in f (0 for none)."""
    if isinstance(f, Not):
        return quantifier_depth(f.sub)
    if isinstance(f, Bin):
        return max(quantifier_depth(f.left), quantifier_depth(f.right))
    if isinstance(f, Quant):
        return 1 + quantifier_depth(f.sub)
    return 0


def _check_expandable(f: Formula, size: int) -> None:
    if not isinstance(size, int) or size < 1:
        raise ValueError("a universe of discourse must have at least one member")
    free = free_variables(f)
    if free:
        raise ValueError(f"not a sentence: {', '.join(free)} is free")
    if any(isinstance(g, (Pred, Eq)) and any(isinstance(t, Op) for t in
                                             (g.args if isinstance(g, Pred) else (g.left, g.right)))
           for g in subformulas(f)):
        raise ValueError("operation symbols are not expanded by this tool")
    if expansion_nodes(f, size) > MAX_NODES:
        raise ExpansionTooLarge(f"the expansion over {size} members would have more than {MAX_NODES} "
                                "parts")


def expand(f: Formula, size: int) -> Formula:
    """The truth-functional expansion of the sentence f over the universe {0, ..., size-1}, with the
    numerals as names (Name('0') ...). ValueError for a formula with a free variable or an operation
    symbol; ExpansionTooLarge when it would have more than MAX_NODES nodes."""
    _check_expandable(f, size)
    return _expand(f, size, {}).formula


def expansion_text(f: Formula, size: int) -> str:
    """The expansion of f laid out as the lecturer lays it out (see the module comment). It reads back
    with parse(text, numerals=True) to expand(f, size)."""
    _check_expandable(f, size)
    return _expand(f, size, {}).text


def _quantifiers_outside_in(f: Formula) -> list:
    """The quantifier occurrences of f, outermost first and left to right (preorder)."""
    out, stack = [], [f]
    while stack:
        g = stack.pop()
        if isinstance(g, Quant):
            out.append(g)
            stack.append(g.sub)
        elif isinstance(g, Not):
            stack.append(g.sub)
        elif isinstance(g, Bin):
            stack.append(g.right)
            stack.append(g.left)
    return out


def expansion_steps(f: Formula, size: int) -> list[str]:
    """The lines of an expansion done one quantifier at a time, from the outside in and left to right,
    as the lecturer does it (∃xFx→∼∀y(Fy↔Gy): first F0∨F1→∼∀y(Fy↔Gy), then the ∀y; every copy of a
    quantifier made by an earlier step is expanded in the same line [OCbafT5WnJ8 09:13, 13:06]). The
    last line is the expansion. A sentence with no quantifier gives one line, itself."""
    _check_expandable(f, size)
    quants = _quantifiers_outside_in(f)
    lines: list[str] = []
    for k in range(1, len(quants) + 1):
        text = _expand(f, size, {}, {id(q) for q in quants[:k]}).text
        if not lines or text != lines[-1]:
            lines.append(text)
    return lines or [show(f)]


# ------------------------------------------------------------------ grading

class Grade(NamedTuple):
    verdict: str        # 'correct', 'wrong', 'error' or 'too_big'
    message: str


def _numeral(t) -> bool:
    return isinstance(t, Name) and t.name.isdigit()


def _sentential_ok(f: Formula) -> bool:
    return all(isinstance(g, (Atom, Pred, Eq, Not, Bin)) for g in subformulas(f))


# The comparison of two expansions is exact: it goes through every model of the universe's size that the
# two can tell apart. A name letter denotes one member (every choice is tried), a numeral its own member;
# a predicate letter applied to the same members is one atomic part however the members are named (Fa
# and F1 are the same part when a denotes 1); an identity is true or false by what its two sides denote.
# The truth table of each choice of denotations is worked out all at once, one bit per row.
MAX_WORK = 400_000         # most formula nodes visited (weighted by rows) in one comparison


def _member(t, den: dict) -> int:
    if _numeral(t):
        return int(t.name)
    if isinstance(t, Name) and t.name in den:
        return den[t.name]
    raise ValueError(f"not a name of a member: {t!r}")


def _compile(f: Formula, parts: dict, texts: list):
    """f as nested tuples for _bits: ('p', i) for its i-th distinct atomic part (parts: text -> i, texts:
    the parts), ('~', sub), (op, left, right)."""
    if isinstance(f, Not):
        return ("~", _compile(f.sub, parts, texts))
    if isinstance(f, Bin):
        return (f.op, _compile(f.left, parts, texts), _compile(f.right, parts, texts))
    if not isinstance(f, (Atom, Pred, Eq)):
        raise ValueError(f"not a quantifier-free formula: {f!r}")
    text = show(f)
    if text not in parts:
        parts[text] = len(texts)
        texts.append(f)
    return ("p", parts[text])


def _ground_key(g, den: dict):
    """What an atomic part is when the name letters denote as in den: True or False for an identity,
    otherwise the text of the ground part ('P', 'F1', 'L(01)'): Fa and F1 are one part when a is 1."""
    if isinstance(g, Eq):
        return _member(g.left, den) == _member(g.right, den)
    if isinstance(g, Pred):
        return show(Pred(g.name, tuple(Name(str(_member(t, den))) for t in g.args)))
    return g.name


def _bits(c, masks: list, all_: int) -> int:
    """The truth value of a compiled formula on every row at once (bit j for row j)."""
    tag = c[0]
    if tag == "p":
        return masks[c[1]]
    if tag == "~":
        return all_ ^ _bits(c[1], masks, all_)
    x, y = _bits(c[1], masks, all_), _bits(c[2], masks, all_)
    if tag == AND:
        return x & y
    if tag == OR:
        return x | y
    if tag == IMP:
        return (all_ ^ x) | y
    return all_ ^ (x ^ y)                               # ↔


def _size(f: Formula) -> int:
    return sum(1 for _ in subformulas(f))


def _name_letters(formulas) -> list[str]:
    out = set()
    for f in formulas:
        for g in subformulas(f):
            terms = g.args if isinstance(g, Pred) else (g.left, g.right) if isinstance(g, Eq) else ()
            out.update(t.name for t in terms if isinstance(t, Name) and not _numeral(t))
    return sorted(out)


def compare(a: Formula, b: Formula, max_atoms: int = MAX_ATOMS, size: int | None = None,
            max_work: int = MAX_WORK):
    """Compare two quantifier-free formulas (numerals and name letters as terms) in every model with
    `size` members (needed only when a name letter occurs). Returns ('equivalent', None),
    ('different', (denotations, row, value of a, value of b)), where denotations gives each name letter's
    member and row the truth values of the atomic parts, or ('too_big', a sentence saying why) when one
    choice of denotations leaves more than max_atoms atomic parts or the whole comparison would visit more
    than max_work formula nodes (weighted by the rows). A difference is only ever reported for a real
    model; running out of budget is never a difference."""
    if not (_sentential_ok(a) and _sentential_ok(b)):
        raise ValueError("compare takes quantifier-free formulas")
    names = _name_letters([a, b])
    if names and not (isinstance(size, int) and size >= 1):
        raise ValueError("a name letter needs the size of the universe")
    parts: dict = {}
    texts: list = []
    ca, cb = _compile(a, parts, texts), _compile(b, parts, texts)
    nodes = _size(a) + _size(b) + len(texts)
    work = 0
    for choice in itertools.product(range(size or 1), repeat=len(names)):
        den = dict(zip(names, choice))
        keys = [_ground_key(g, den) for g in texts]
        letters = sorted({k for k in keys if not isinstance(k, bool)})
        if len(letters) > max_atoms:
            return "too_big", (f"The two expansions have {len(letters)} different atomic parts; the app "
                               f"compares expansions by truth table only up to {max_atoms} "
                               f"({2 ** max_atoms:,} rows), so it cannot grade this one.")
        rows = 1 << len(letters)
        work += nodes * (1 + rows // 4096)
        if work > max_work:
            return "too_big", ("Comparing the two expansions in every model of this size would take "
                               "too long (too many atomic parts or name letters), so the app cannot grade "
                               "this one.")
        all_ = (1 << rows) - 1
        column = {}
        for i, k in enumerate(letters):
            half = 1 << i
            column[k] = _repeat(((1 << half) - 1) << half, 2 * half, rows // (2 * half))
        masks = [(all_ if k else 0) if isinstance(k, bool) else column[k] for k in keys]
        va_bits = _bits(ca, masks, all_)
        diff = va_bits ^ _bits(cb, masks, all_)
        if diff:
            j = (diff & -diff).bit_length() - 1
            row = {k: bool(j >> i & 1) for i, k in enumerate(letters)}
            va = bool(va_bits >> j & 1)
            return "different", (den, row, va, not va)
    return "equivalent", None


def _row_text(den: dict, row: dict) -> str:
    parts = [f"{a} denotes {d}" for a, d in den.items()]
    parts += [f"{k}: {'T' if v else 'F'}" for k, v in row.items()]
    return ("When " + ", ".join(parts)) if parts else "In every model of this size"


def grade_expansion(sentence: Formula, size: int, text: str) -> Grade:
    """Grade a student's expansion of the sentence over {0, ..., size-1}: 'correct' when it has no
    quantifier and no variable, uses only the sentence's letters and the members' numerals, and has the
    same truth value as the app's expansion in every model with `size` members (compare); 'wrong' when
    it does not (a model where they differ is given: what each name letter denotes and the values of the
    atomic parts); 'error' when it cannot be graded as it stands; 'too_big' when the comparison would go
    beyond the grading limits (never 'wrong' for that)."""
    if not text.strip():
        return Grade("error", "Nothing was entered.")
    try:
        attempt = parse(text, numerals=True)
    except ParseError as err:
        return Grade("error", f"Not well formed: {err.message}.")
    quants = [g for g in subformulas(attempt) if isinstance(g, Quant)]
    if quants:
        q = quants[-1]
        return Grade("error", f"Your expansion still has a quantifier ({q.q}{q.var} in {show(q)}). Expand "
                              "every quantifier: a universal becomes a conjunction and an existential a "
                              "disjunction, one part for each member of the UD.")
    free = free_variables(attempt)
    if free:
        return Grade("error", f"{', '.join(free)} {'is a variable' if len(free) == 1 else 'are variables'}: "
                              "in an expansion every variable is replaced by the numeral of a member "
                              "(F0, G(01)).")
    try:
        key = expand(sentence, size)
    except ValueError as err:
        return Grade("error", f"This sentence cannot be expanded here: {err}.")
    problem = _letter_problem(attempt, sentence, size)
    if problem:
        return Grade("error", problem)
    verdict, info = compare(attempt, key, size=size)
    if verdict == "too_big":
        return Grade("too_big", info)
    if verdict == "different":
        den, row, va, vb = info
        tf = lambda v: "true" if v else "false"   # noqa: E731
        return Grade("wrong", f"Not equivalent to the expansion. {_row_text(den, row)}, your expansion is "
                              f"{tf(va)} but the expansion of {show(sentence)} is {tf(vb)}.")
    if attempt == key:
        return Grade("correct", "Correct: this is the expansion.")
    note = ""
    want = _main(key)
    if _main(attempt) != want and want is not None:
        note = (f" Its main connective differs from the app's ({want}): the lecturer keeps the main "
                "connective of the original sentence, with brackets to show it.")
    return Grade("correct", "Correct: truth-functionally equivalent to the expansion, though not laid "
                            "out the same way (Show the expansion compares)." + note)


def _main(f: Formula) -> str | None:
    if isinstance(f, Not):
        return NOT
    if isinstance(f, Bin):
        return f.op
    return None


def _letter_problem(attempt: Formula, sentence: Formula, size: int) -> str | None:
    try:
        sig_a = signature(attempt)
    except SignatureError as err:
        return f"{err}: each predicate letter must always have the same number of terms."
    sig_s = signature(sentence)
    preds = dict(sig_s.preds)
    for p, k in sig_a.preds:
        if p not in preds:
            return f"{p} is not in the sentence, so it cannot be in its expansion."
        if preds[p] != k:
            return (f"{p} takes {k} term{'s' if k != 1 else ''} in your expansion but {preds[p]} in the "
                    "sentence.")
    for a in sig_a.atoms:
        if a not in sig_s.atoms:
            return f"{a} is not in the sentence, so it cannot be in its expansion."
    for a in sig_a.names:
        if a.isdigit():
            if int(a) >= size:
                return (f"{a} is not a member of the UD {{{', '.join(str(d) for d in range(size))}}}: the "
                        "expansion uses only the members' numerals.")
        elif a not in sig_s.names:
            return f"the name letter {a} is not in the sentence, so it cannot be in its expansion."
    if sig_a.ops:
        return "operation symbols are not used in these expansions."
    return None


def typable(f: Formula, size: int) -> str | None:
    """Why the expansion of f over `size` members cannot be set as a task (None if it can): too many
    parts, more symbols than a sentence may have, or more atomic parts than the grader compares."""
    try:
        text = expansion_text(f, size)
    except ValueError as err:
        return str(err)
    if symbol_count(text) > MAX_SYMBOLS:
        return (f"its expansion over {size} members has more than {MAX_SYMBOLS} symbols, which is the "
                "limit for a typed sentence")
    key = expand(f, size)
    atoms = len({show(g) for g in subformulas(key) if isinstance(g, (Atom, Pred))})
    if atoms > MAX_ATOMS:
        return (f"its expansion over {size} members has {atoms} atomic parts; the app compares expansions "
                f"by truth table only up to {MAX_ATOMS}")
    verdict, why = compare(key, key, size=size)
    if verdict == "too_big":
        return f"its expansion over {size} members cannot be graded: {why}"
    return None

