"""Finite models for the predicate language of syntax.py, and a search for a model in which two
sentences get different truth values. No GTK.

A model has a non-empty universe {0, 1, ..., n-1} (the lecturer uses 0, 1, 2 for the members of an
abstract universe of discourse, research/unit9.md §3), an extension for each predicate letter (a set
of members for a one-place letter, a set of ordered tuples for a many-place one), a truth value for
each sentence letter, a member for each name letter and a full table for each operation symbol.

find_difference only ever shows that two sentences are NOT equivalent (a model where one is true and
the other false). Finding no such model among small models proves nothing, and find_difference never
claims it does: the result says how far the search went.

decide_monadic is different: for MONADIC sentences (one-place predicates, names, sentence letters; no
identity, no operation symbols) it decides equivalence exactly, with the proof in the comment above
it, and says "too_big" rather than guess when the work would be too large.
"""

from __future__ import annotations

import itertools
import math
import random
from dataclasses import dataclass, field
from typing import NamedTuple

from .syntax import (ALL, AND, BINARY, IFF, IMP, OR, SOME, Atom, Bin, Eq, Formula, Name, Not, Op, Pred,
                     Quant, Var, free_variables, subformulas)

DEFAULT_MAX_SIZE = 3
# Most models checked at one universe size: when there are more, this many are picked at random.
DEFAULT_BUDGET = 1 << 19
# A cap on the work at one size, in 64-bit word operations (bitwise operations on a batch, worst
# case): it keeps long sentences with many nested quantifiers from taking seconds.
DEFAULT_WORK = 4_000_000
_OVERHEAD = 64
# Caps on one batch: how many choices a model of one size may have (a sentence letter, each tuple a
# predicate may hold, each name, each argument tuple of an operation), and how many bits of masks may
# be held at once (32 MB). Past them the size is skipped or the batch made smaller, and the coverage
# says so.
MAX_CHOICES = 2048
MAX_MASK_BITS = 1 << 28
# The models of one size are evaluated in chunks of at most this many models, one chunk after the other.
# When every model is tried the result is the same as for one big batch (the first model, in the same
# numbering, that tells the sentences apart); a random sample is drawn chunk by chunk, each from its own
# generator, so changing this number changes which models a sample holds (not how many or how they are
# picked), and the search stops at the first chunk that finds a difference. Big integers of a few hundred kilobytes make Python ask the operating system for
# fresh memory on every operation (and a hardened allocator gives it back every time), so a search
# over millions of models spent two thirds of its time in the kernel; with masks of this size they stay
# in ordinary memory and the same search takes a fraction of the time.
CHUNK_BITS = 1 << 16
SEED = 245
# The deepest formula (counting every connective, quantifier, atom and term on the longest path from the
# root) that the decision and search functions accept. Text read by syntax.parse has at most
# MAX_SYMBOLS = 200 symbols, so it is never deeper than this; only a hand-built AST can be.
MAX_DEPTH = 200
# Most steps (one per formula node visited) a single evaluate() may take when it is given a budget; the
# searches use it when they re-check a model they have found, so that a pathological sentence ends in
# "not verified" and never in a long wait.
RECHECK_WORK = 400_000


class SignatureError(ValueError):
    """A letter is used in two incompatible ways (with two numbers of terms, or as a name and as an
    operation symbol)."""


class TooDeepError(ValueError):
    """A formula is nested more than MAX_DEPTH deep (only a hand-built AST can be)."""


class WorkExceeded(RuntimeError):
    """evaluate() was given a work budget and used it up. Not a ValueError on purpose: callers that
    catch bad input must not mistake it for one."""


class WorkBudget:
    """A work budget shared by several evaluate() calls: each call takes its steps from `left`, and the
    call that would go below zero raises WorkExceeded (`left` is then 0)."""

    def __init__(self, steps: int):
        self.left = steps


_WORDS = {0: "no", 1: "one", 2: "two", 3: "three", 4: "four", 5: "five", 6: "six"}


def _terms_word(n: int) -> str:
    return f"{_WORDS.get(n, n)} term{'s' if n != 1 else ''}"


# -------------------------------------------------------------------------- signature

@dataclass(frozen=True)
class Signature:
    """The non-logical letters of some formulas: sentence letters, predicate letters with their
    number of places, name letters, and operation symbols with their number of places. Each is sorted
    by letter."""
    atoms: tuple = ()          # ('P', 'Q')
    preds: tuple = ()          # (('F', 1), ('L', 2))
    names: tuple = ()          # ('a',)
    ops: tuple = ()            # (('f', 1),)


def _walk_terms(t, names: dict, ops: dict) -> None:
    if isinstance(t, Name):
        if t.name in ops:
            raise SignatureError(f"{t.name} is used both as a name and as an operation symbol "
                                 f"with {_terms_word(ops[t.name])}")
        names[t.name] = 0
    elif isinstance(t, Op):
        k = len(t.args)
        if t.name in names:
            raise SignatureError(f"{t.name} is used both as a name and as an operation symbol "
                                 f"with {_terms_word(k)}")
        if ops.get(t.name, k) != k:
            raise SignatureError(f"the operation symbol {t.name} is used with "
                                 f"{_terms_word(ops[t.name])} and with {_terms_word(k)}")
        ops[t.name] = k
        for s in t.args:
            _walk_terms(s, names, ops)


def signature(formulas) -> Signature:
    """Collect the letters of one formula or several. Raises SignatureError when one letter is used
    with two different numbers of terms."""
    if not isinstance(formulas, (list, tuple)):
        formulas = [formulas]
    atoms: set = set()
    preds: dict = {}
    names: dict = {}
    ops: dict = {}
    for f in formulas:
        for g in subformulas(f):
            if isinstance(g, Atom):
                atoms.add(g.name)
            elif isinstance(g, Pred):
                k = len(g.args)
                if preds.get(g.name, k) != k:
                    raise SignatureError(f"{g.name} is used with {_terms_word(preds[g.name])} and with "
                                         f"{_terms_word(k)}")
                preds[g.name] = k
                for t in g.args:
                    _walk_terms(t, names, ops)
            elif isinstance(g, Eq):
                _walk_terms(g.left, names, ops)
                _walk_terms(g.right, names, ops)
    return Signature(tuple(sorted(atoms)), tuple(sorted(preds.items())), tuple(sorted(names)),
                     tuple(sorted(ops.items())))


# ------------------------------------------------------------------------------ model

@dataclass
class Model:
    """A finite model. preds maps a predicate letter to a set of tuples of members (a one-place
    letter may be given a set of plain members: {0, 2} means {(0,), (2,)}); atoms maps sentence
    letters to True/False; names maps name letters to members; ops maps an operation symbol to a dict
    from argument tuples to members, defined for every tuple."""
    size: int
    preds: dict = field(default_factory=dict)
    atoms: dict = field(default_factory=dict)
    names: dict = field(default_factory=dict)
    ops: dict = field(default_factory=dict)

    def __post_init__(self):
        if not isinstance(self.size, int) or self.size < 1:
            raise ValueError("a universe of discourse must have at least one member")
        members = range(self.size)
        preds = {}
        for letter, ext in self.preds.items():
            tuples = frozenset(t if isinstance(t, tuple) else (t,) for t in ext)
            if len({len(t) for t in tuples}) > 1:
                raise ValueError(f"the extension of {letter} mixes tuples of different lengths")
            if any(x not in members for t in tuples for x in t):
                raise ValueError(f"the extension of {letter} has something outside the universe")
            preds[letter] = tuples
        self.preds = preds
        for letter, d in self.names.items():
            if d not in members:
                raise ValueError(f"the name {letter} picks out something outside the universe")
        for letter, table in self.ops.items():
            if len({len(args) for args in table}) > 1:
                raise ValueError(f"the table of {letter} mixes different numbers of places")
            if any(v not in members or any(x not in members for x in args)
                   for args, v in table.items()):
                raise ValueError(f"the table of {letter} goes outside the universe")
        self.atoms = {k: bool(v) for k, v in self.atoms.items()}


# ------------------------------------------------------------------------- evaluation

def _term_value(t, m: Model, env: dict) -> int:
    if isinstance(t, Var):
        if t.name not in env:
            raise ValueError(f"the variable {t.name} is free and the assignment gives it no value")
        return env[t.name]
    if isinstance(t, Name):
        if t.name not in m.names:
            raise ValueError(f"the model gives the name {t.name} no member")
        return m.names[t.name]
    args = tuple(_term_value(s, m, env) for s in t.args)
    try:
        return m.ops[t.name][args]
    except KeyError:
        raise ValueError(f"the model gives {t.name} no value for {args}") from None


_TERMS = (Var, Name, Op)
_FORMULAS = (Atom, Pred, Eq, Not, Bin, Quant)


def _children(g) -> tuple:
    """The parts of an AST node, after checking that the node is well formed: a known kind, a known
    connective or quantifier tag, text where text belongs, terms where terms belong. ValueError if not."""
    if isinstance(g, Atom):
        if not isinstance(g.name, str):
            raise ValueError(f"not a formula: {g!r}")
        return ()
    if isinstance(g, (Var, Name)):
        if not isinstance(g.name, str):
            raise ValueError(f"not a term: {g!r}")
        return ()
    if isinstance(g, (Pred, Op)):
        if not isinstance(g.name, str) or not isinstance(g.args, tuple) or not g.args:
            raise ValueError(f"not a formula or term: {g!r}")
        kids, kind = g.args, _TERMS
    elif isinstance(g, Eq):
        kids, kind = (g.left, g.right), _TERMS
    elif isinstance(g, Not):
        kids, kind = (g.sub,), _FORMULAS
    elif isinstance(g, Bin):
        if g.op not in BINARY:
            raise ValueError(f"unknown connective {g.op!r}")
        kids, kind = (g.left, g.right), _FORMULAS
    elif isinstance(g, Quant):
        if g.q not in (ALL, SOME):
            raise ValueError(f"unknown quantifier {g.q!r}")
        if not isinstance(g.var, str):
            raise ValueError(f"not a formula: {g!r}")
        kids, kind = (g.sub,), _FORMULAS
    else:
        raise ValueError(f"not a formula: {g!r}")
    if not all(isinstance(k, kind) for k in kids):
        raise ValueError(f"not a well-formed formula: {g!r}")
    return kids


def check_ast(f) -> dict:
    """Check the AST f before anything recurses over it, and return {id(node): the variables free in
    that node} for every node. Raises ValueError for a node of an unknown kind, an unknown connective or
    quantifier tag, or a part of the wrong kind, and TooDeepError when f is nested more than MAX_DEPTH
    deep. Walks with an explicit stack, never hashes or compares nodes, and visits a node shared by two
    parents once: it cannot overflow the stack however deep f is."""
    free, height = {}, {}
    stack = [(f, False)]
    while stack:
        g, done = stack.pop()
        key = id(g)
        if key in height:
            continue
        kids = _children(g)
        if not done:
            stack.append((g, True))
            stack.extend((k, False) for k in kids if id(k) not in height)
            continue
        h = 1 + max((height[id(k)] for k in kids), default=0)
        if h > MAX_DEPTH:
            raise TooDeepError(f"the sentence is nested more than {MAX_DEPTH} deep, which is the limit")
        height[key] = h
        if isinstance(g, Var):
            free[key] = frozenset((g.name,))
        elif isinstance(g, Quant):
            free[key] = free[id(g.sub)] - {g.var}
        else:
            free[key] = frozenset().union(*(free[id(k)] for k in kids)) if kids else frozenset()
    return free


def evaluate(f: Formula, model: Model, assignment: dict | None = None, work: int | WorkBudget | None = None,
             memo_limit: int | None = None) -> bool:
    """The truth value of f in the model. Free variables take their members from assignment
    (variable letter -> member). A quantifier whose variable does not occur free in its body is skipped
    (the universe is not empty), and the value of every connective or quantifier subformula is
    remembered by the members its free variables have, so a subformula is worked out once for each
    different set of members of its own free variables and no more. With `work` given (a number of steps
    or a WorkBudget shared with other calls), WorkExceeded is raised after that many steps (a step is
    one subformula visited). With `memo_limit`, at most that many values are remembered (the rest are
    worked out again when needed, within the same budget), which bounds the memory. ValueError for an AST
    that is not well formed, TooDeepError for one nested more than MAX_DEPTH deep."""
    free = check_ast(f)
    env = dict(assignment or {})
    if any(v not in range(model.size) for v in env.values()):
        raise ValueError("the assignment gives a variable something outside the universe")
    if not isinstance(work, WorkBudget):
        return _Evaluator(model, free, work, memo_limit)(f, env)
    ev = _Evaluator(model, free, work.left, memo_limit)
    try:
        return ev(f, env)
    finally:
        work.left = max(0, ev.left)


class _Evaluator:
    def __init__(self, model: Model, free: dict, work: int | None, memo_limit: int | None = None):
        self.m, self.free, self.left = model, free, work
        self.keys = {}              # id(node) -> its free variables, as a sorted tuple
        self.sizes = {}             # id(atomic formula) -> how many terms it holds
        self.memo = {}
        self.room = memo_limit      # how many more values may be remembered (None: no limit)

    def _charge(self, steps: int) -> None:
        if self.left is not None:
            self.left -= steps
            if self.left < 0:
                raise WorkExceeded("evaluate: the work budget is used up")

    def _terms(self, f) -> int:
        """How many terms (operation terms and their parts included) the atomic formula f holds."""
        n = self.sizes.get(id(f))
        if n is None:
            n, stack = 0, list(f.args if isinstance(f, Pred) else (f.left, f.right))
            while stack:
                t = stack.pop()
                n += 1
                if isinstance(t, Op):
                    stack.extend(t.args)
            self.sizes[id(f)] = n
        return n

    def _key(self, f, env: dict):
        names = self.keys.get(id(f))
        if names is None:
            names = self.keys[id(f)] = tuple(sorted(self.free[id(f)]))
        return (id(f), tuple(env.get(v) for v in names))

    def __call__(self, f: Formula, env: dict) -> bool:
        m = self.m
        if self.left is not None:
            self.left -= 1
            if self.left < 0:
                raise WorkExceeded("evaluate: the work budget is used up")
        negated = False
        while isinstance(f, Not):
            f, negated = f.sub, not negated
            self._charge(1)                  # a run of negations is work too (review gate 3j, finding 4)
        if isinstance(f, Atom):
            if f.name not in m.atoms:
                raise ValueError(f"the model gives the sentence letter {f.name} no truth value")
            value = m.atoms[f.name]
        elif isinstance(f, Pred):
            if f.name not in m.preds:
                raise ValueError(f"the model gives the predicate letter {f.name} no extension")
            self._charge(self._terms(f))     # one step for every term looked up
            value = tuple(_term_value(t, m, env) for t in f.args) in m.preds[f.name]
        elif isinstance(f, Eq):
            self._charge(self._terms(f))
            value = _term_value(f.left, m, env) == _term_value(f.right, m, env)
        else:
            key = self._key(f, env)
            value = self.memo.get(key)
            if value is None:
                value = self._compound(f, env)
                if self.room is None:
                    self.memo[key] = value
                elif self.room > 0:
                    self.memo[key] = value
                    self.room -= 1
        return value != negated

    def _compound(self, f: Formula, env: dict) -> bool:
        if isinstance(f, Bin):
            a = self(f.left, env)
            if f.op == AND:
                return a and self(f.right, env)
            if f.op == OR:
                return a or self(f.right, env)
            if f.op == IMP:
                return (not a) or self(f.right, env)
            return a == self(f.right, env)                 # IFF: check_ast allowed no other tag
        if f.var not in self.free[id(f.sub)]:              # the body does not mention the variable
            return self(f.sub, env)
        missing = object()
        saved = env.get(f.var, missing)
        want = f.q == ALL                    # ∀ stops at the first member that makes it false
        value = want
        for d in range(self.m.size):
            env[f.var] = d
            if self(f.sub, env) != want:
                value = not want
                break
        if saved is missing:
            del env[f.var]
        else:
            env[f.var] = saved
        return value


# ---------------------------------------------------------------------- description

def _member_list(items) -> str:
    return "{" + ", ".join(items) + "}"


def describe_model(model: Model) -> str:
    """The model in the course's layout (research/unit9.md §3): the UD, then each predicate letter
    with its extension in set brackets (ordered tuples for a many-place letter), sentence letters,
    then name letters with the member they pick out (no set brackets), then operation tables."""
    lines = [f"UD: {_member_list(str(d) for d in range(model.size))}"]
    for letter in sorted(model.preds):
        ext = sorted(model.preds[letter])
        if ext and len(ext[0]) == 1:
            lines.append(f"{letter}: {_member_list(str(t[0]) for t in ext)}")
        else:
            lines.append(f"{letter}: {_member_list('(' + ','.join(map(str, t)) + ')' for t in ext)}")
    for letter in sorted(model.atoms):
        lines.append(f"{letter}: {'true' if model.atoms[letter] else 'false'}")
    for letter in sorted(model.names):
        lines.append(f"{letter}: {model.names[letter]}")
    for letter in sorted(model.ops):
        table = model.ops[letter]
        lines.append(f"{letter}: " + ", ".join(f"{letter}({','.join(map(str, args))})={table[args]}"
                                               for args in sorted(table)))
    return "\n".join(lines)




# --------------------------------------------------------------- the space of models
#
# The search checks many models at once. All the models of one size over a signature are described by
# "choices": one yes/no choice for each sentence letter and for each tuple that a predicate's extension
# may or may not contain, and one choice of member for each name and for each argument tuple of an
# operation. A batch of models is numbered 0, 1, 2, ...; for every choice the batch keeps big integers
# whose bit j says what model j chose. A formula is then evaluated on the whole batch with bitwise
# operations, and its value is an integer whose bit j is its truth value in model j.

class _Batch:
    def __init__(self, sig: Signature, n: int, width: int, yes: dict, member: dict):
        self.sig, self.n, self.width = sig, n, width
        self.all = (1 << width) - 1
        self.yes = yes              # ('s', P) or ('p', F, tuple) -> mask of models that say yes
        self.member = member        # ('n', a) or ('o', f, tuple) -> [mask of models choosing 0, 1, ...]

    # -- evaluation
    def term(self, t, env: dict):
        """A fixed member (an int) for a variable; otherwise a list of masks, one per member."""
        if isinstance(t, Var):
            return env[t.name]
        if isinstance(t, Name):
            return self.member[("n", t.name)]
        args = [self.term(s, env) for s in t.args]
        if all(isinstance(x, int) for x in args):
            return self.member[("o", t.name, tuple(args))]
        out = [0] * self.n
        for combo, mask in self._combos(args):
            for d, m in enumerate(self.member[("o", t.name, combo)]):
                out[d] |= mask & m
        return out

    def _combos(self, values):
        """Every way of picking one member for each term, with the mask of models where the terms
        have those members (models where it is impossible are skipped)."""
        options = [[(x, self.all)] if isinstance(x, int) else [(d, m) for d, m in enumerate(x) if m]
                   for x in values]
        for combo in itertools.product(*options):
            mask = self.all
            for _, m in combo:
                mask &= m
            if mask:
                yield tuple(d for d, _ in combo), mask

    def formula(self, f: Formula, env: dict) -> int:
        negated = False
        while isinstance(f, Not):
            f, negated = f.sub, not negated
        if isinstance(f, Atom):
            value = self.yes[("s", f.name)]
        elif isinstance(f, Pred):
            args = [self.term(t, env) for t in f.args]
            if all(isinstance(x, int) for x in args):
                value = self.yes[("p", f.name, tuple(args))]
            else:
                value = 0
                for combo, mask in self._combos(args):
                    value |= mask & self.yes[("p", f.name, combo)]
        elif isinstance(f, Eq):
            left, right = self.term(f.left, env), self.term(f.right, env)
            value = 0
            for combo, mask in self._combos([left, right]):
                if combo[0] == combo[1]:
                    value |= mask
        elif isinstance(f, Bin):
            a = self.formula(f.left, env)
            if f.op == AND:
                value = a & self.formula(f.right, env) if a else 0
            elif f.op == OR:
                value = a | self.formula(f.right, env) if a != self.all else a
            elif f.op == IMP:
                value = (self.all ^ a) | self.formula(f.right, env) if a else self.all
            elif f.op == IFF:
                value = self.all ^ (a ^ self.formula(f.right, env))
            else:
                raise ValueError(f"unknown connective {f.op}")
        elif isinstance(f, Quant):
            universal = f.q == ALL
            value = self.all if universal else 0
            for d in range(self.n):
                part = self.formula(f.sub, {**env, f.var: d})
                if universal:
                    value &= part
                    if not value:
                        break
                else:
                    value |= part
                    if value == self.all:
                        break
        else:
            raise ValueError(f"not a formula: {f!r}")
        return self.all ^ value if negated else value

    # -- reading one model back
    def model(self, j: int) -> Model:
        sig, n = self.sig, self.n
        atoms = {a: bool(self.yes[("s", a)] >> j & 1) for a in sig.atoms}
        preds = {p: {t for t in itertools.product(range(n), repeat=k) if self.yes[("p", p, t)] >> j & 1}
                 for p, k in sig.preds}
        names = {a: self._chosen(("n", a), j) for a in sig.names}
        ops = {o: {t: self._chosen(("o", o, t), j) for t in itertools.product(range(n), repeat=k)}
               for o, k in sig.ops}
        return Model(n, preds, atoms, names, ops)

    def _chosen(self, key, j: int) -> int:
        return next(d for d, m in enumerate(self.member[key]) if m >> j & 1)


def _choices(sig: Signature, n: int) -> tuple[list, list]:
    yes_no = [("s", a) for a in sig.atoms]
    yes_no += [("p", p, t) for p, k in sig.preds for t in itertools.product(range(n), repeat=k)]
    pick = [("n", a) for a in sig.names]
    pick += [("o", o, t) for o, k in sig.ops for t in itertools.product(range(n), repeat=k)]
    return yes_no, pick


def _choice_counts(sig: Signature, n: int) -> tuple[int, int]:
    """(yes/no choices, member choices) of a model with n members, without listing them."""
    return (len(sig.atoms) + sum(n ** k for _, k in sig.preds),
            len(sig.names) + sum(n ** k for _, k in sig.ops))


def model_count(sig: Signature, n: int) -> int:
    """How many models with n members there are over these letters."""
    yes_no, pick = _choice_counts(sig, n)
    return 2 ** yes_no * n ** pick


def _repeat(pattern: int, length: int, times: int) -> int:
    """pattern (length bits) written `times` times side by side, by doubling."""
    out, out_len = 0, 0
    piece, piece_len = pattern, length
    while times:
        if times & 1:
            out |= piece << out_len
            out_len += piece_len
        times >>= 1
        if times:
            piece |= piece << piece_len
            piece_len *= 2
    return out


def _digit_window(d: int, stride: int, radix: int, lo: int, width: int) -> int:
    """The mask (bit i for model lo + i, for i < width) of the models whose digit is d, where model j
    has digit (j // stride) % radix in this choice."""
    period = radix * stride
    if stride >= width:                       # at most two runs of equal digits fall in the window
        out, pos, i = 0, lo, 0
        while i < width:
            take = min((pos // stride + 1) * stride - pos, width - i)
            if (pos // stride) % radix == d:
                out |= ((1 << take) - 1) << i
            i += take
            pos += take
        return out
    off = lo % period
    times = (off + width + period - 1) // period
    return (_repeat(((1 << stride) - 1) << (d * stride), period, times) >> off) & ((1 << width) - 1)


class _EveryModel:
    """Every model of size n, each exactly once (model j is j written in the mixed radix of the
    choices, the last choice changing fastest), handed out as batches of consecutive models."""

    def __init__(self, sig: Signature, n: int):
        self.sig, self.n = sig, n
        yes_no, pick = _choices(sig, n)
        self.width = 2 ** len(yes_no) * n ** len(pick)
        self.radices = []                     # (key, radix, stride)
        stride = 1
        for key, r in reversed([(key, 2) for key in yes_no] + [(key, n) for key in pick]):
            self.radices.append((key, r, stride))
            stride *= r

    def batch(self, lo: int, hi: int) -> _Batch:
        w = hi - lo
        yes, member = {}, {}
        for key, r, stride in self.radices:
            if key[0] in ("s", "p"):          # a yes/no choice: keep the mask of the yeses
                yes[key] = _digit_window(1, stride, 2, lo, w)
            else:
                member[key] = [_digit_window(d, stride, r, lo, w) for d in range(r)]
        return _Batch(self.sig, self.n, w, yes, member)


def _random_members(rng: random.Random, width: int, n: int) -> list:
    """Split `width` models at random among n members (about evenly): one mask per member."""
    if n == 1:
        return [(1 << width) - 1]
    everything = (1 << width) - 1
    bits = (n - 1).bit_length()
    masks = [0] * n
    open_ = everything
    for _ in range(6):                  # each round settles at least half of what is still open
        draws = [rng.getrandbits(width) for _ in range(bits)]
        flipped = [everything ^ r for r in draws]
        settled = 0
        for d in range(n):
            m = open_
            for b in range(bits):
                m &= draws[b] if d >> b & 1 else flipped[b]
            masks[d] |= m
            settled |= m
        open_ ^= settled
        if not open_:
            break
    for d in range(n):                  # what is left (about 1 in 4,000 for n = 3) goes to one member
        if open_:
            take = open_ if d == n - 1 else open_ & rng.getrandbits(width)
            masks[d] |= take
            open_ ^= take
    return masks


class _RandomModels:
    """`width` models of size n picked at random (independently, so repeats are possible), handed out
    as batches of consecutive models. Each batch is drawn when it is asked for, from its own generator
    seeded from `base` and the number of its first model, so the whole sample is deterministic and
    never held in memory at once (it does depend on how it is cut into batches: CHUNK_BITS)."""

    def __init__(self, sig: Signature, n: int, width: int, base: int):
        self.sig, self.n, self.width, self.base = sig, n, width, base

    def batch(self, lo: int, hi: int) -> _Batch:
        w = hi - lo
        rng = random.Random(self.base << 40 | lo // 64)
        yes_no, pick = _choices(self.sig, self.n)
        yes = {key: rng.getrandbits(w) for key in yes_no}
        member = {key: _random_members(rng, w, self.n) for key in pick}
        return _Batch(self.sig, self.n, w, yes, member)


def _cost(f: Formula, n: int, depth: int = 0) -> int:
    """About how many bitwise operations evaluating f on a batch takes, at most."""
    while isinstance(f, Not):
        f = f.sub
    if isinstance(f, Bin):
        return 1 + _cost(f.left, n, depth) + _cost(f.right, n, depth)
    if isinstance(f, Quant):
        return n + _cost(f.sub, n, depth + 1)
    if isinstance(f, (Pred, Eq)):
        terms = f.args if isinstance(f, Pred) else (f.left, f.right)
        fixed = sum(1 for t in terms if not isinstance(t, Var))
        return n ** depth * (1 + 2 * n ** (fixed + _op_depth(terms)))
    return n ** depth


def _op_depth(terms) -> int:
    return sum(len(t.args) + _op_depth(t.args) for t in terms if isinstance(t, Op))


# --------------------------------------------------------------------------- search

class SizeReport(NamedTuple):
    size: int          # number of members in the universe
    total: int | None  # how many models of this size there are (None: too many letters to count)
    checked: int       # how many models were evaluated
    sampled: bool      # True when they were picked at random rather than all of them

    @property
    def exhaustive(self) -> bool:
        """Every model of this size was checked."""
        return not self.sampled and self.checked >= self.total


class Coverage(NamedTuple):
    """How far a search went: one report per universe size tried, smallest first."""
    sizes: tuple
    max_size: int

    @property
    def exhaustive_up_to(self) -> int:
        """The largest n such that every model of every size 1..n was checked (0 if none)."""
        n = 0
        for r in self.sizes:
            if r.size != n + 1 or not r.exhaustive:
                break
            n = r.size
        return n

    def describe(self) -> str:
        """In words, e.g. 'all 4 models with 1 member, all 256 models with 2 members and 1,048,576
        models with 3 members picked at random (out of 134,217,728)'."""
        parts = []
        for r in self.sizes:
            things = f"{r.size} member{'s' if r.size != 1 else ''}"
            if r.exhaustive:
                parts.append(f"all {_count(r.total)} model{'s' if r.total != 1 else ''} with {things}")
            elif r.checked:
                parts.append(f"{_count(r.checked)} models with {things} picked at random (out of "
                             f"{_count(r.total)})")
            else:
                parts.append(f"no models with {things} (too much to check for these sentences)")
        if len(parts) > 1:
            return ", ".join(parts[:-1]) + " and " + parts[-1]
        return parts[0] if parts else "no models"


def _count(n: int) -> str:
    if n < 10 ** 12:
        return f"{n:,}"
    return f"about 10^{len(str(n)) - 1}"


class Difference(NamedTuple):
    model: Model
    a_true: bool       # the truth value of the first sentence in the model (the second has the other)


def find_difference(a: Formula, b: Formula, max_size: int = DEFAULT_MAX_SIZE,
                    budget: int = DEFAULT_BUDGET, work: int = DEFAULT_WORK, seed: int = SEED,
                    min_size: int = 1) -> tuple[Difference | None, Coverage]:
    """Look for a model in which the sentences a and b get different truth values, trying universes
    of min_size, min_size + 1, ..., max_size members in turn (1 to max_size unless min_size is given).
    At each size every model is tried when there are at most `budget` of them (and the work cap allows
    that many); otherwise a seeded random sample of `budget` models (fewer if the work cap says so);
    `seed` picks the sample. Deterministic. Returns
    (Difference or None, Coverage); the model of a Difference is the first one found and has been
    re-checked with evaluate(). If that re-check would take more than RECHECK_WORK steps the model is
    not used, the search stops and says that size was not checked.

    None means only that no difference was found among the models tried; it is NOT a proof that the
    sentences are equivalent. ValueError for an AST that is not well formed or has a free variable,
    TooDeepError for one nested more than MAX_DEPTH deep."""
    for f in (a, b):
        check_ast(f)
        free = free_variables(f)
        if free:
            raise ValueError(f"not a sentence: {', '.join(free)} is free")
    sig = signature([a, b])
    reports = []
    for n in range(max(1, min_size), max_size + 1):
        yes_no, pick = _choice_counts(sig, n)
        if yes_no + pick > MAX_CHOICES:          # e.g. a predicate with many places: skip this size
            reports.append(SizeReport(n, None, 0, True))
            continue
        total = 2 ** yes_no * n ** pick
        ops = _cost(a, n) + _cost(b, n)
        # work is counted in 64-bit words, plus about 64 words' worth of overhead for every operation
        allowed = min(budget, max(0, work // ops - _OVERHEAD) * 64,
                      MAX_MASK_BITS // (yes_no + n * pick or 1) // 64 * 64)
        sampled = total > allowed
        if not sampled:
            source = _EveryModel(sig, n)
        elif allowed >= 64:
            source = _RandomModels(sig, n, allowed, seed * 1000 + n)
        else:
            reports.append(SizeReport(n, total, 0, True))
            continue
        width = source.width
        step = max(64, CHUNK_BITS // 64 * 64)
        for lo in range(0, width, step):
            hi = min(lo + step, width)
            batch = source.batch(lo, hi)
            diff = batch.formula(a, {}) ^ batch.formula(b, {})
            if diff:
                break
        reports.append(SizeReport(n, total, hi, sampled))
        if diff:
            j = (diff & -diff).bit_length() - 1             # the first model that tells them apart
            model = batch.model(j)
            try:
                va, vb = evaluate(a, model, work=RECHECK_WORK), evaluate(b, model, work=RECHECK_WORK)
            except WorkExceeded:             # cannot be confirmed in time: not used, size not counted
                reports[-1] = SizeReport(n, total, 0, True)
                break
            if va == vb:                     # the batch and evaluate() disagree: a bug, never hide it
                raise AssertionError("model search: batch and single-model evaluation disagree")
            return Difference(model, va), Coverage(tuple(reports), max_size)
    return None, Coverage(tuple(reports), max_size)


# ------------------------------------------------------------ deciding the monadic fragment
#
# Exact equivalence for MONADIC sentences: sentence letters, one-place predicate letters, names,
# variables, connectives and quantifiers; no identity, no operation symbol, no predicate of two or
# more places.
#
# THE MATHEMATICS (why a finite check decides equivalence here)
#
# Let a and b be monadic sentences and F1 ... Fk the predicate letters occurring in either. The TYPE of
# a member d of a model M is the set of those letters true of d (coded as a k-bit number t: bit i is
# set when d is in the extension of the i-th letter, in alphabetical order). Let S be the set of types
# realised in M (non-empty, because M's universe is). The canonical model M' has universe S; Fi is
# true of t exactly when i is in t; each name denotes the type of the member it denotes in M; each
# sentence letter has its value in M. The map h(d) = type of d is onto S, and it is a strong
# homomorphism: d is in Fi^M iff h(d) is in Fi^M', and h(c^M) = c^M' for every name c.
#
# Claim: for every equality-free formula φ over these letters and every assignment s of members of M
# to variables, M ⊨ φ[s] iff M' ⊨ φ[h∘s]. Induction on φ. Sentence letter: same value by definition.
# Fi(v) or Fi(c): the term denotes d (= s(v) or c^M) in M and h(d) in M', and d ∈ Fi^M iff
# h(d) ∈ Fi^M'. Connectives: immediate. ∀xψ: M ⊨ ∀xψ[s] iff for every d, M ⊨ ψ[s(x↦d)], iff (by
# the hypothesis) for every d, M' ⊨ ψ[(h∘s)(x↦h(d))], iff for every t ∈ S, M' ⊨ ψ[(h∘s)(x↦t)],
# because h is ONTO S; ∃ likewise. (The step needs only the semantics of x↦d, so vacuous quantifiers,
# a variable rebound inside its own scope and nested quantifiers are all covered; it needs no
# equality, which h does not preserve.) For a sentence the assignment does not matter, so M and M'
# agree on a and on b. Letters occurring in neither sentence do not affect their truth values.
#
# Hence a and b are logically equivalent iff they agree on every canonical model: a non-empty set S
# of types, a member of S for each name, a truth value for each sentence letter. Each canonical model
# is an ordinary model with at most 2^k members, so any difference found is shown in an ordinary
# Model and re-checked with evaluate().
#
# Two exact procedures use this.
#
# (A) TYPE SETS: every canonical model is checked, all at once with the bit-parallel encoding of
#     _Batch: one yes/no choice per type ("t is in S0"), k yes/no choices per name (its type) and one
#     per sentence letter; the universe of an encoding is S0 plus the types of the names, so every
#     canonical model occurs (take S0 = S) and every encoding is a canonical model, except S0 empty
#     with no names (an empty universe), which is masked out. Works for any monadic sentences, but
#     there are 2^(2^k + k·names + letters) encodings, so it is used only for small k.
#
# (B) PROFILES, for FLAT sentences: monadic sentences in which every quantifier subformula is itself
#     a sentence (no variable occurs free in it: ∀x(Fx → ∃yGy) is flat; ∀x∃y(Fx ∧ Gy) is not).
#     Outside all quantifiers a sentence is a truth function of its sentence letters, its atoms Fc
#     (letter applied to a name) and its quantifier subformulas. Inside ∃xφ (or ∀xφ) the body φ is a
#     truth function of the same things and of the atoms Fx, so in a canonical model, once the
#     values of the letters, the atoms Fc and the (closed) quantifier subformulas within φ are fixed,
#     φ picks out a set X of types, and ∃xφ is true iff S meets X (∀xφ: iff S ⊆ X).
#     A PROFILE is a truth value for each sentence letter, each atom Fc and each quantifier
#     subformula of a or b. Every model has a profile (its actual values), and a and b get the values
#     their truth functions give on it. A profile is realised by a canonical model S exactly when:
#       S ⊆ U, where U is the set of types allowed by every quantifier subformula: not in X for
#           ∃xφ false, in X for ∀xφ true (X computed from the profile);
#       S meets every "must" set: X for ∃xφ true, the complement of X for ∀xφ false, and for each
#           name c the types agreeing with the profile's atoms Fc (c's own type must be in S);
#       S is not empty.
#     (Values of nested quantifier subformulas used to compute X are themselves among the checked
#     conditions, so the profile is consistent.) Such an S exists iff U is not empty and U meets
#     every must set: if some S works, U ⊇ S does too; conversely S = U works. So: a and b are
#     equivalent iff their truth functions agree on every profile that passes this test. Profiles
#     where the truth functions agree need no test at all; for one where they differ and the test
#     passes, a small S (a greedy hitting set of the must sets inside U) is built, each name sent to a
#     type of S that fits its atoms, and the resulting model is re-checked with evaluate().
#
# Both procedures are deterministic, and each returns "too_big" rather than guess when its count
# exceeds a limit.

MONADIC_LIMIT = 1 << 22        # most encodings (A) or profiles (B) one decision may consider
MONADIC_WORK = 300_000_000     # cap on the estimated work, in 64-bit word operations (about 0.4 s)
_INNER_BITS = 18               # procedure A works on batches of at most 2^18 encodings
_FLAT_MAX_LETTERS = 12         # procedure B: types are bits of a 2^k-bit integer


class Decision(NamedTuple):
    verdict: str        # "equivalent", "different" or "too_big"
    info: object        # equivalent / too_big: a dict saying what was checked; different: a Difference


def is_monadic(f: Formula) -> bool:
    """True when f uses only sentence letters, one-place predicate letters applied to a variable or a
    name, connectives and quantifiers: no identity, no operation symbol, no predicate of two or more
    places. (Free variables are allowed here; decide_monadic wants sentences.) ValueError for an AST
    with an unknown kind of node or tag, TooDeepError for one nested more than MAX_DEPTH deep."""
    check_ast(f)
    for g in subformulas(f):
        if isinstance(g, Eq):
            return False
        if isinstance(g, Pred):
            if len(g.args) != 1 or not isinstance(g.args[0], (Var, Name)):
                return False
        elif not isinstance(g, (Atom, Not, Bin, Quant)):
            return False
    return True


def _quant_occurrences(f: Formula):
    """Every quantifier occurrence in f (an explicit stack: no recursion)."""
    stack = [f]
    while stack:
        g = stack.pop()
        if isinstance(g, Quant):
            yield g
            stack.append(g.sub)
        elif isinstance(g, Not):
            stack.append(g.sub)
        elif isinstance(g, Bin):
            stack.append(g.left)
            stack.append(g.right)


def is_flat(f: Formula) -> bool:
    """A monadic formula in which every quantifier subformula has no free variable."""
    return is_monadic(f) and all(not free_variables(q) for q in _quant_occurrences(f))


def _letters(a: Formula, b: Formula):
    sig = signature([a, b])
    return [p for p, _ in sig.preds], list(sig.names), list(sig.atoms)


def _canonical_count(k: int, names: int, letters: int) -> int:
    """How many canonical models there are: non-empty sets S of the 2^k types, a member of S for each
    name, a value for each sentence letter."""
    types = 1 << k
    return (1 << letters) * sum(math.comb(types, j) * j ** names for j in range(1, types + 1))


def _model_from_types(types_used, preds, name_type: dict, atoms: dict) -> Model:
    """The ordinary model whose members 0, 1, ... are the given types (in increasing order)."""
    order = sorted(set(types_used))
    index = {t: i for i, t in enumerate(order)}
    ext = {p: {index[t] for t in order if t >> i & 1} for i, p in enumerate(preds)}
    return Model(len(order), ext, dict(atoms), {c: index[t] for c, t in name_type.items()})


def _checked_difference(a, b, model: Model) -> Difference:
    """The model as a Difference, after evaluate() confirms it; WorkExceeded if that takes more than
    RECHECK_WORK steps (decide_monadic then says too_big)."""
    va, vb = evaluate(a, model, work=RECHECK_WORK), evaluate(b, model, work=RECHECK_WORK)
    if va == vb:                     # never hide a bug: the procedure and evaluate() disagree
        raise AssertionError("monadic decision: the model found does not tell the sentences apart")
    return Difference(model, va)


def decide_monadic(a: Formula, b: Formula, limit: int = MONADIC_LIMIT,
                   work: int = MONADIC_WORK) -> Decision:
    """Decide exactly whether the monadic sentences a and b are logically equivalent (see the comment
    above for the proof). Returns Decision("equivalent", info), Decision("different", Difference) with
    a model re-checked by evaluate(), or Decision("too_big", info) when more than `limit` cases (or
    more than `work` estimated word operations) would be needed, when a formula is nested more than
    MAX_DEPTH deep, or when re-checking the model found would take more than RECHECK_WORK steps.
    Deterministic. Raises ValueError when a or b is not a monadic sentence or is not a well-formed AST
    (an unknown kind of node, connective or quantifier)."""
    try:
        for f in (a, b):
            if not is_monadic(f):
                raise ValueError("not a monadic formula")
            free = free_variables(f)
            if free:
                raise ValueError(f"not a sentence: {', '.join(free)} is free")
    except TooDeepError as err:
        return Decision("too_big", {"reason": str(err)})
    preds, names, atoms = _letters(a, b)
    reasons = []
    try:
        if is_flat(a) and is_flat(b):
            result = _decide_flat(a, b, preds, names, atoms, limit, work)
            if result.verdict != "too_big":
                return result
            reasons.append(result.info["reason"])
        result = _decide_types(a, b, preds, names, atoms, limit, work)
    except WorkExceeded:
        return Decision("too_big", {"reason": "checking the model found would take too long"})
    if result.verdict == "too_big" and reasons:
        result.info["reason"] = "; ".join(reasons + [result.info["reason"]])
    return result


# ---- (A) every set of types, bit-parallel

def _types_cost(f: Formula, T: int, calls: int = 1) -> int:
    """Upper bound on the bitwise operations _TypeBatch.formula does for f when called `calls` times
    (quantifier subformulas with at most one free variable are remembered per batch)."""
    total = 0
    stack = [(f, calls)]
    while stack:
        g, n = stack.pop()
        while isinstance(g, Not):
            total += n
            g = g.sub
        total += n
        if isinstance(g, Bin):
            stack.append((g.left, n))
            stack.append((g.right, n))
        elif isinstance(g, Quant):
            free = len(free_variables(g))
            done = min(n, T ** free) if free <= 1 else n
            total += 2 * T * done
            stack.append((g.sub, done * T))
    return total


class _TypeBatch:
    """A batch of canonical-model encodings: bit j of every mask is encoding j of this batch."""

    def __init__(self, preds, names, atoms, inner: int, outer_index: int):
        self.k, self.T = len(preds), 1 << len(preds)
        self.pindex = {p: i for i, p in enumerate(preds)}
        self.width = 1 << inner
        self.all = (1 << self.width) - 1
        self.keys = ([("S", t) for t in range(self.T)] + [("n", c, i) for c in names for i in range(self.k)]
                     + [("s", p) for p in atoms])
        self.inner, self.outer_index = inner, outer_index
        self.value = {}
        for c, key in enumerate(self.keys):
            if c < inner:                    # bit j of the batch has (j >> c) & 1 for this choice
                half = 1 << c
                self.value[key] = _repeat(((1 << half) - 1) << half, 2 * half, self.width // (2 * half))
            else:
                self.value[key] = self.all if outer_index >> (c - inner) & 1 else 0
        self.realised = []
        for t in range(self.T):
            r = self.value[("S", t)]
            for c in names:
                is_t = self.all
                for i in range(self.k):
                    bit = self.value[("n", c, i)]
                    is_t &= bit if t >> i & 1 else self.all ^ bit
                r |= is_t
            self.realised.append(r)
        self.valid = 0
        for r in self.realised:
            self.valid |= r
        self.memo = {}
        self.free = {}

    def formula(self, f: Formula, env: dict) -> int:
        negated = False
        while isinstance(f, Not):
            f, negated = f.sub, not negated
        if isinstance(f, Atom):
            value = self.value[("s", f.name)]
        elif isinstance(f, Pred):
            i, arg = self.pindex[f.name], f.args[0]
            if isinstance(arg, Var):
                value = self.all if env[arg.name] >> i & 1 else 0
            else:
                value = self.value[("n", arg.name, i)]
        elif isinstance(f, Bin):
            a = self.formula(f.left, env)
            if f.op == AND:
                value = a & self.formula(f.right, env) if a else 0
            elif f.op == OR:
                value = a | self.formula(f.right, env) if a != self.all else a
            elif f.op == IMP:
                value = (self.all ^ a) | self.formula(f.right, env) if a else self.all
            elif f.op == IFF:
                value = self.all ^ (a ^ self.formula(f.right, env))
            else:
                raise ValueError(f"unknown connective {f.op}")
        elif isinstance(f, Quant):
            free = self.free.get(id(f))
            if free is None:
                free = self.free[id(f)] = tuple(free_variables(f))
            key = (id(f), tuple(env[v] for v in free)) if len(free) <= 1 else None
            if key is not None and key in self.memo:
                value = self.memo[key]
            else:
                universal = f.q == ALL
                value = self.all if universal else 0
                for t in range(self.T):
                    r = self.realised[t]
                    if not r:
                        continue
                    part = self.formula(f.sub, {**env, f.var: t})
                    if universal:
                        value &= (self.all ^ r) | part
                        if not value:
                            break
                    else:
                        value |= r & part
                        if value == self.all:
                            break
                if key is not None:
                    self.memo[key] = value
        else:
            raise ValueError(f"not a monadic formula: {f!r}")
        return self.all ^ value if negated else value

    def smallest(self, diff: int) -> tuple[int, int]:
        """(universe size, encoding) of the first encoding in diff with the fewest members."""
        exactly = [self.all] + [0] * self.T       # exactly[s]: encodings with s types realised so far
        for r in self.realised:
            nr = self.all ^ r
            for s in range(self.T, 0, -1):
                exactly[s] = (exactly[s] & nr) | (exactly[s - 1] & r)
            exactly[0] &= nr
        for s in range(1, self.T + 1):
            hit = diff & exactly[s]
            if hit:
                return s, (hit & -hit).bit_length() - 1
        raise AssertionError("monadic decision: a difference with no universe")

    def model(self, j: int, preds, names, atoms) -> Model:
        def chosen(key):
            c = self.keys.index(key)
            return (j >> c & 1) if c < self.inner else (self.outer_index >> (c - self.inner) & 1)
        name_type = {c: sum(chosen(("n", c, i)) << i for i in range(self.k)) for c in names}
        types = [t for t in range(self.T) if chosen(("S", t))] + list(name_type.values())
        return _model_from_types(types, preds, name_type, {p: bool(chosen(("s", p))) for p in atoms})


def _decide_types(a, b, preds, names, atoms, limit, work) -> Decision:
    k = len(preds)
    T = 1 << k
    choices = T + k * len(names) + len(atoms)
    info = {"method": "type sets", "predicates": k, "names": len(names), "sentence letters": len(atoms)}
    if k > 4 or choices > limit.bit_length() - 1:
        info["reason"] = (f"{_count(1 << choices)} encodings of models with {k} predicate letters, "
                          f"{len(names)} names and {len(atoms)} sentence letters (limit {_count(limit)})")
        return Decision("too_big", info)
    inner = min(choices, _INNER_BITS)
    batches = 1 << (choices - inner)
    ops = _types_cost(a, T) + _types_cost(b, T) + T * (len(names) * (k + 1) + 1) + 3 * T * T + 4
    estimate = ops * ((1 << inner) // 64 + _OVERHEAD) * batches
    if estimate > work:
        info["reason"] = f"about {_count(estimate)} word operations (limit {_count(work)})"
        return Decision("too_big", info)
    best = None
    for o in range(batches):
        batch = _TypeBatch(preds, names, atoms, inner, o)
        diff = (batch.formula(a, {}) ^ batch.formula(b, {})) & batch.valid
        if diff:
            size, j = batch.smallest(diff)
            if best is None or size < best[0]:
                best = (size, batch.model(j, preds, names, atoms))
                if size == 1:
                    break
    if best is not None:
        return Decision("different", _checked_difference(a, b, best[1]))
    info["models"] = _canonical_count(k, len(names), len(atoms))
    info["encodings"] = 1 << choices
    return Decision("equivalent", info)


# ---- (B) flat sentences: profiles

class _FlatParts:
    """The parts of a profile of flat sentences, numbered 0, 1, ...: each quantifier subformula
    (equal subformulas share a number: they are sentences, so they have one truth value in a model),
    each atom Fc, each sentence letter."""

    def __init__(self, formulas, atoms):
        self.quants = []            # (number, the quantifier subformula), first occurrence of each
        self.number = {}            # id of a quantifier occurrence -> its number
        seen, name_atoms = {}, set()
        for f in formulas:
            for q in _quant_occurrences(f):
                if q not in seen:
                    seen[q] = len(seen)
                    self.quants.append(q)
                self.number[id(q)] = seen[q]
            for g in subformulas(f):
                if isinstance(g, Pred) and isinstance(g.args[0], Name):
                    name_atoms.add((g.name, g.args[0].name))
        self.name_atoms = sorted(name_atoms)
        base = len(self.quants)
        self.atom_number = {fc: base + i for i, fc in enumerate(self.name_atoms)}
        base += len(self.name_atoms)
        self.letter_number = {p: base + i for i, p in enumerate(atoms)}
        self.count = base + len(atoms)

    def truth(self, f: Formula, part, all_: int, var=None, pred_mask=None) -> int:
        """f evaluated with part(number) (an int mask) as the value of each part. With var given, an
        atom F(var) is pred_mask[F] (types as bits); f has no other free variable."""
        negated = False
        while isinstance(f, Not):
            f, negated = f.sub, not negated
        if isinstance(f, Atom):
            v = part(self.letter_number[f.name])
        elif isinstance(f, Quant):
            v = part(self.number[id(f)])
        elif isinstance(f, Pred):
            arg = f.args[0]
            if isinstance(arg, Name):
                v = part(self.atom_number[(f.name, arg.name)])
            elif var is not None and arg.name == var:
                v = pred_mask[f.name]
            else:
                raise ValueError("not a flat sentence")
        elif isinstance(f, Bin):
            x = self.truth(f.left, part, all_, var, pred_mask)
            y = self.truth(f.right, part, all_, var, pred_mask)
            if f.op == AND:
                v = x & y
            elif f.op == OR:
                v = x | y
            elif f.op == IMP:
                v = (all_ ^ x) | y
            elif f.op == IFF:
                v = all_ ^ (x ^ y)
            else:
                raise ValueError(f"unknown connective {f.op}")
        else:
            raise ValueError(f"not a monadic formula: {f!r}")
        return all_ ^ v if negated else v


def _flat_size(f: Formula) -> int:
    """Nodes of f that _FlatParts.truth visits: a quantifier subformula counts one."""
    n, stack = 0, [f]
    while stack:
        g = stack.pop()
        n += 1
        if isinstance(g, Not):
            stack.append(g.sub)
        elif isinstance(g, Bin):
            stack.append(g.left)
            stack.append(g.right)
    return n


# Procedure B evaluates node by node in Python, so each node costs this many word operations of the
# work cap at least (measured: about the same time per unit of work as procedure A).
_FLAT_NODE = 640


def _decide_flat(a, b, preds, names, atoms, limit, work) -> Decision:
    k = len(preds)
    parts = _FlatParts([a, b], atoms)
    info = {"method": "profiles", "predicates": k, "names": len(names), "sentence letters": len(atoms),
            "quantifier subformulas": len(parts.quants)}
    G = 1 << parts.count
    if k > _FLAT_MAX_LETTERS or parts.count > limit.bit_length() - 1:
        info["reason"] = (f"{_count(G)} profiles over {parts.count} parts and {k} predicate letters "
                          f"(limit {_count(limit)}, at most {_FLAT_MAX_LETTERS} predicate letters)")
        return Decision("too_big", info)
    # 1. the truth functions of a and b on every profile at once (bit j = profile j; part c of
    #    profile j is bit c of j)
    all_g = (1 << G) - 1
    masks = []
    for c in range(parts.count):
        half = 1 << c
        masks.append(_repeat(((1 << half) - 1) << half, 2 * half, G // (2 * half)))
    spent = (_flat_size(a) + _flat_size(b)) * (G // 64 + _FLAT_NODE)
    if spent > work:
        info["reason"] = f"about {_count(spent)} word operations (limit {_count(work)})"
        return Decision("too_big", info)
    differ = parts.truth(a, masks.__getitem__, all_g) ^ parts.truth(b, masks.__getitem__, all_g)
    info["profiles"] = G
    # 2. a profile where they differ counts only if some model has it
    T = 1 << k
    all_t = (1 << T) - 1
    pred_mask = {p: sum(1 << t for t in range(T) if t >> i & 1) for i, p in enumerate(preds)}
    per_profile = (sum(_flat_size(q.sub) for q in parts.quants) + 4 * len(parts.name_atoms) + 8) * \
        (T // 64 + _FLAT_NODE) + G // 512
    checked, best = 0, None
    for j in _set_bits(differ, G):
        spent += per_profile
        if spent > work:
            if best is not None:
                break               # a checked difference is in hand; stop looking for a smaller one
            info["reason"] = (f"more than {_count(work)} word operations checking profiles "
                              f"({checked} of {_count(bin(differ).count('1'))} checked)")
            return Decision("too_big", info)
        checked += 1
        const = lambda c: all_t if j >> c & 1 else 0          # noqa: E731
        allowed, must = all_t, []
        for n, q in enumerate(parts.quants):
            x = parts.truth(q.sub, const, all_t, q.var, pred_mask)     # the types φ is true of
            true = j >> n & 1
            if q.q == SOME:
                if true:
                    must.append(x)                   # S meets X
                else:
                    allowed &= all_t ^ x             # S misses X
            elif q.q == ALL:
                if true:
                    allowed &= x                     # S inside X
                else:
                    must.append(all_t ^ x)           # S meets the complement of X
            else:
                raise ValueError(f"unknown quantifier {q.q}")
        fits = {}
        for c in names:                              # the types that fit the atoms Fc of the profile
            m = all_t
            for p, c2 in parts.name_atoms:
                if c2 == c:
                    m &= pred_mask[p] if j >> parts.atom_number[(p, c)] & 1 else all_t ^ pred_mask[p]
            fits[c] = m
        sets = [m & allowed for m in must] + [fits[c] & allowed for c in names]
        if not allowed or not all(sets):
            continue                                 # no model has this profile
        chosen, cost = _hitting_set(allowed, sets, T)
        spent += cost
        name_type = {c: next(t for t in chosen if fits[c] >> t & 1) for c in names}
        letters = {p: bool(j >> parts.letter_number[p] & 1) for p in atoms}
        model = _model_from_types(chosen, preds, name_type, letters)
        if best is None or model.size < best.size:
            best = model
            if model.size == 1:
                break
    if best is not None:
        return Decision("different", _checked_difference(a, b, best))
    info["realisable checked"] = checked
    info["work"] = spent
    return Decision("equivalent", info)


def _set_bits(mask: int, width: int):
    """The positions of the 1 bits of mask, in increasing order (one pass over its bytes)."""
    for i, byte in enumerate(mask.to_bytes((width + 7) // 8, "little")):
        if byte:
            for bit in range(8):
                if byte >> bit & 1:
                    yield 8 * i + bit


def _hitting_set(allowed: int, sets: list, T: int) -> list:
    """A small set of types inside `allowed` meeting every set (greedy: the type meeting the most
    sets not yet met, the smallest on a tie), one type at least; and about how much work that took."""
    chosen, open_ = [], list(sets)
    candidates = [t for t in range(T) if allowed >> t & 1]
    cost = T // 8
    while open_:
        t = max(candidates, key=lambda u: (sum(s >> u & 1 for s in open_), -u))
        cost += len(candidates) * len(open_) * 16
        chosen.append(t)
        open_ = [s for s in open_ if not s >> t & 1]
    return (chosen or candidates[:1]), cost
