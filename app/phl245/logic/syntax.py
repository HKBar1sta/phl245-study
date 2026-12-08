"""Formulas of the PHL245 system: data types, parser and printers.

Everything here follows research/rules_spec.md sections 1 and 2 (lectures plus Parsons' textbook):

* sentence letters P-Z, predicate letters A-O, name letters a-h, variables i-z,
  operation symbols a-h followed by a bracketed list of terms;
* official notation: one pair of parentheses for every binary connective, none anywhere else;
* informal notation: outer parentheses may go; a conjunction or disjunction may stand bare beside an
  arrow; a run of only conjunctions (or only disjunctions) groups to the left, so the right-most one
  is the main connective;
* not well formed: conjunction mixed with disjunction at one level, two arrows at one level,
  parentheses round anything that is not a binary formula, unbalanced parentheses.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Iterator, NamedTuple, Union

NOT, AND, OR, IMP, IFF = "∼", "∧", "∨", "→", "↔"
ALL, SOME = "∀", "∃"
BINARY = (AND, OR, IMP, IFF)
MAX_LENGTH = 4000                     # raw ceiling: longest text parse() will read, in characters
MAX_SYMBOLS = 200                     # structural limit: see symbol_count
_PAIRS = {"(": ")", "[": "]", "‹": "›"}
ARROWS = (IMP, IFF)

SENTENCE_LETTERS = "PQRSTUVWXYZ"
PREDICATE_LETTERS = "ABCDEFGHIJKLMNO"
NAME_LETTERS = "abcdefgh"
VARIABLE_LETTERS = "ijklmnopqrstuvwxyz"
_NUMBER_WORDS = {1: "one", 2: "two", 3: "three", 4: "four", 5: "five", 6: "six"}


# --------------------------------------------------------------------------- terms

@dataclass(frozen=True)
class Var:
    name: str

    def __str__(self) -> str:
        return self.name


@dataclass(frozen=True)
class Name:
    name: str

    def __str__(self) -> str:
        return self.name


@dataclass(frozen=True)
class Op:
    """An operation symbol applied to terms, e.g. f(x)."""
    name: str
    args: tuple

    def __str__(self) -> str:
        return f"{self.name}({_join_terms(self.args)})"


Term = Union[Var, Name, Op]


def _join_terms(terms: tuple) -> str:
    # The textbook writes many-place terms with no commas, T(ab) and L(af(x)); the parser accepts
    # commas too, but the printers never write them.
    return "".join(str(t) for t in terms)


# ------------------------------------------------------------------------ formulas

@dataclass(frozen=True)
class Atom:
    """A sentence letter."""
    name: str


@dataclass(frozen=True)
class Pred:
    """A predicate letter with one or more terms."""
    name: str
    args: tuple


@dataclass(frozen=True)
class Eq:
    """Identity between two terms (symbolization only)."""
    left: Term
    right: Term


@dataclass(frozen=True)
class Not:
    sub: "Formula"


@dataclass(frozen=True)
class Bin:
    op: str
    left: "Formula"
    right: "Formula"


@dataclass(frozen=True)
class Quant:
    q: str
    var: str
    sub: "Formula"


Formula = Union[Atom, Pred, Eq, Not, Bin, Quant]


class ParseError(ValueError):
    """The text is not a well-formed formula. `pos` is the character offset of the problem."""

    def __init__(self, message: str, pos: int = 0):
        super().__init__(message)
        self.message = message
        self.pos = pos


# ----------------------------------------------------------------------- tokenizer

_ALIASES = [
    ("<->", IFF), ("<=>", IFF), ("↔", IFF), ("≡", IFF),
    ("->", IMP), ("=>", IMP), ("→", IMP), ("⊃", IMP),
    ("/\\", AND), ("&", AND), ("∧", AND), ("^", AND), ("·", AND),
    ("\\/", OR), ("|", OR), ("∨", OR),
    ("≠", "≠"), ("!=", "≠"),
    ("~", NOT), ("∼", NOT), ("¬", NOT), ("-", NOT), ("˜", NOT),
    ("∀", ALL), ("@", ALL), ("∃", SOME), ("$", SOME),
    ("(", "("), (")", ")"), ("[", "("), ("]", ")"), ("‹", "("), ("›", ")"),
    (",", ","), ("=", "="),
]


def tokenize(text: str, numerals: bool = False) -> list[tuple[str, str, int]]:
    """Return (kind, value, position) triples. kind is 'sym' or 'letter', and with numerals=True also
    'num' for a digit 0 to 9 (expansion notation, where numerals name the members of the universe:
    F0, G(01); research/frames/OCbafT5WnJ8.md section 5). Without it a digit is not a symbol."""
    out = []
    i = 0
    while i < len(text):
        ch = text[i]
        if ch.isspace():
            i += 1
            continue
        for alias, sym in _ALIASES:
            if text.startswith(alias, i):
                out.append(("sym", sym, i))
                i += len(alias)
                break
        else:
            if ch.isascii() and ch.isalpha():
                out.append(("letter", ch, i))
                i += 1
            elif numerals and ch in "0123456789":
                out.append(("num", ch, i))
                i += 1
            else:
                raise ParseError(f"'{ch}' is not a symbol of the language", i)
    return out


# -------------------------------------------------------------------------- parser

class _Parser:
    def __init__(self, text: str, numerals: bool = False):
        self.text = text
        self.toks = tokenize(text, numerals)
        self.i = 0

    # token helpers
    def peek(self, k: int = 0):
        j = self.i + k
        return self.toks[j] if j < len(self.toks) else ("end", "", len(self.text))

    def at(self, value: str, k: int = 0) -> bool:
        kind, val, _ = self.peek(k)
        return kind == "sym" and val == value

    def take(self):
        tok = self.peek()
        self.i += 1
        return tok

    # grammar
    def match(self, open_pos: int) -> None:
        """Take the closing bracket and check it is the kind that goes with the opening one at
        open_pos: ( with ), [ with ], ‹ with ›."""
        _, _, pos = self.take()
        opener, closer = self.text[open_pos], self.text[pos]
        if _PAIRS[opener] != closer:
            raise ParseError(f"the '{opener}' must be closed by '{_PAIRS[opener]}', not '{closer}'", pos)

    def parse(self) -> Formula:
        if not self.toks:
            raise ParseError("nothing was entered", 0)
        node, _ = self.level()
        kind, val, pos = self.peek()
        if kind != "end":
            if val == ")":
                raise ParseError("there is a closing parenthesis with no opening one", pos)
            raise ParseError(f"unexpected '{val}' here", pos)
        return node

    def level(self) -> tuple[Formula, bool]:
        """One bracket level: a junction, optionally joined to another by a single arrow.

        Returns the formula and whether it is 'bare', i.e. a single unit with no connective added
        at this level (used to reject parentheses round a non-binary formula).
        """
        left, bare = self.junction()
        kind, val, pos = self.peek()
        if kind == "sym" and val in ARROWS:
            self.take()
            right, _ = self.junction()
            kind2, val2, pos2 = self.peek()
            if kind2 == "sym" and val2 in ARROWS:
                raise ParseError(
                    "two arrows at the same level: add parentheses to show which is the main "
                    "connective (the right-most rule applies only to runs of ∧ or runs of ∨)", pos2)
            return Bin(val, left, right), False
        return left, bare

    def junction(self) -> tuple[Formula, bool]:
        node = self.unary()
        kind, val, pos = self.peek()
        if not (kind == "sym" and val in (AND, OR)):
            return node, True
        op = val
        while True:
            kind, val, pos = self.peek()
            if not (kind == "sym" and val in (AND, OR)):
                break
            if val != op:
                raise ParseError(
                    "∧ and ∨ are mixed at the same level: add parentheses to show which is the "
                    "main connective", pos)
            self.take()
            node = Bin(op, node, self.unary())      # left grouping: right-most is main
        return node, False

    def unary(self) -> Formula:
        kind, val, pos = self.peek()
        if kind == "end":
            raise ParseError("the formula stops where a sentence is expected", pos)
        if kind == "sym":
            if val == NOT:
                self.take()
                return Not(self.unary())
            if val in (ALL, SOME):
                self.take()
                k2, v2, p2 = self.take()
                if k2 != "letter" or v2 not in VARIABLE_LETTERS:
                    raise ParseError(
                        "a quantifier must be followed by a variable (a lowercase letter i to z)", p2)
                return Quant(val, v2, self.unary())
            if val == "(":
                self.take()
                inner, bare = self.level()
                if not self.at(")"):
                    k2, v2, p2 = self.peek()
                    if k2 == "end":
                        raise ParseError("an opening parenthesis is never closed", pos)
                    raise ParseError(f"unexpected '{v2}' here", p2)
                self.match(pos)
                if bare:
                    raise ParseError(
                        "parentheses go only around a sentence built with a binary connective: "
                        "never around a sentence letter, an atomic formula, a negation, a "
                        "quantified formula, or a sentence that already has its parentheses", pos)
                return inner
            if val == ")":
                raise ParseError("a sentence is expected before this closing parenthesis", pos)
            raise ParseError(f"'{val}' cannot start a sentence", pos)
        # a letter
        if val in SENTENCE_LETTERS:
            self.take()
            k2, v2, p2 = self.peek()
            if self.at_term():
                raise ParseError(
                    f"{val} is a sentence letter (P to Z), so it cannot take a name or variable; "
                    "predicate letters are A to O", p2)
            return Atom(val)
        if val in PREDICATE_LETTERS:
            return self.predicate()
        if val.islower() or kind == "num":
            return self.identity()
        raise ParseError(f"'{val}' cannot start a sentence", pos)

    def predicate(self) -> Formula:
        """A one-place predicate is followed directly by its term (Fa); a many-place predicate keeps
        its terms together in parentheses (L(ab)). The lecturer: "in multiplace predicates we always
        use brackets ... we will never see something like F(x) because that's single place"."""
        _, letter, pos = self.take()
        args: list[Term] = []
        if self.at("("):
            open_pos = self.take()[2]
            args = self.term_list()
            if not self.at(")"):
                k2, v2, p2 = self.peek()
                raise ParseError("the parentheses after the predicate letter must hold only "
                                 "names, variables or operation terms", p2)
            self.match(open_pos)
            if len(args) == 1:
                raise ParseError(
                    f"a one-place predicate takes its term with no parentheses: write "
                    f"{letter}{args[0]}", pos)
        elif self.at_term():
            args.append(self.term())
            if self.at_term():
                raise self._unbracketed_terms(letter, args)
        if not args:
            raise ParseError(
                f"{letter} is a predicate letter (A to O), so it needs a name or variable after it; "
                "sentence letters are P to Z", pos)
        return Pred(letter, tuple(args))

    def _unbracketed_terms(self, letter: str, args: list) -> ParseError:
        """The error for a predicate letter followed by several terms with no brackets (Fdx): the
        lecturer marks this as not well formed [k8h-dH5hkVw 13:30]. Say how many terms the letter
        has here and how it would be written with its terms in brackets."""
        pos = self.peek()[2]
        try:
            while self.at_term():
                args.append(self.term())
        except ParseError:
            return ParseError("a predicate with more than one term must be written with its terms in "
                              f"brackets, like {letter}(xy)", pos)
        n = len(args)
        count = _NUMBER_WORDS.get(n, str(n))
        return ParseError(
            f"{letter} is used here with {count} terms, but a predicate with more than one term must "
            f"be written with its terms in brackets: {letter}({_join_terms(tuple(args))})", pos)

    def at_term(self) -> bool:
        kind, val, _ = self.peek()
        return (kind == "letter" and val.islower()) or kind == "num"

    def term_list(self) -> list[Term]:
        """Terms with or without commas between them (ab, a,b); a comma must be followed by a term."""
        terms: list[Term] = []
        while self.at_term():
            terms.append(self.term())
            if self.at(","):
                self.take()
                if not self.at_term():
                    raise ParseError("a comma in a list of terms must be followed by a term",
                                     self.peek()[2])
        return terms

    def term(self) -> Term:
        kind, val, pos = self.take()
        if kind == "num":                         # expansion notation only: a numeral names a member
            return Name(val)
        if kind != "letter" or not val.islower():
            raise ParseError("a name or variable (a lowercase letter) is expected here", pos)
        if val in NAME_LETTERS:
            if self.at("("):
                open_pos = self.take()[2]
                args = self.term_list()
                if not args or not self.at(")"):
                    raise ParseError("an operation symbol must be followed by its terms in "
                                     "parentheses", self.peek()[2])
                self.match(open_pos)
                return Op(val, tuple(args))
            return Name(val)
        return Var(val)

    def identity(self) -> Formula:
        pos = self.peek()[2]
        left = self.term()
        if self.at("="):
            self.take()
            return Eq(left, self.term())
        if self.at("≠"):
            self.take()
            return Not(Eq(left, self.term()))
        raise ParseError("a name or variable cannot stand alone: it must follow a predicate "
                         "letter or be part of an identity", pos)


def symbol_count(text: str) -> int:
    """The structural size of a text: its characters other than spaces, brackets and commas. The
    printers add spaces and brackets and drop commas, so this is the measure that their output
    cannot exceed. (≠ counts twice because it prints as ∼ and =.)"""
    return sum(2 if ch == "≠" else 1 for ch in text
               if not ch.isspace() and ch not in "()[]‹›,")


def parse(text: str, numerals: bool = False) -> Formula:
    """Parse official or informal notation. Raises ParseError if not well formed, or if the text is
    longer than MAX_LENGTH characters or has more than MAX_SYMBOLS symbols (spaces, brackets and
    commas not counted). Within these limits, official() and informal() print text that parse()
    reads back to the same formula, and every later recursion stays shallow.

    numerals=True reads the lecturer's expansion notation, in which the numerals 0 to 9 are names of
    the members of a finite universe (F0, G(01), ∼M(10)); each becomes Name('0') and so on. The lecturer
    says this notation is "technically not well formed" (the numerals are not in the language) and uses
    it anyway [OCbafT5WnJ8 07:04]; the default parser keeps rejecting numerals."""
    if len(text) > MAX_LENGTH:
        raise ParseError(f"the text is longer than {MAX_LENGTH} characters, which is the limit", MAX_LENGTH)
    if symbol_count(text) > MAX_SYMBOLS:
        raise ParseError(f"the sentence has more than {MAX_SYMBOLS} symbols (spaces, brackets and "
                         "commas are not counted), which is the limit", 0)
    try:
        return _Parser(text, numerals).parse()
    except RecursionError:
        raise ParseError("the sentence is nested too deeply to read", 0) from None


def split_top_level(text: str, sep: str = ",") -> list[str]:
    """text cut at each `sep` character that is outside every bracket the parser reads ((), [] and ‹›),
    so that a comma between the terms of a predicate, L(x,y), stays inside its sentence. A closing
    bracket with no opening one is left for parse() to report. Every piece is returned, empty or not."""
    closers = set(_PAIRS.values())
    pieces, depth, start = [], 0, 0
    for i, ch in enumerate(text):
        if ch in _PAIRS:
            depth += 1
        elif ch in closers:
            depth = max(0, depth - 1)
        elif ch == sep and depth == 0:
            pieces.append(text[start:i])
            start = i + 1
    pieces.append(text[start:])
    return pieces


def try_parse(text: str, numerals: bool = False) -> tuple[Formula | None, ParseError | None]:
    try:
        return parse(text, numerals), None
    except ParseError as err:
        return None, err


# ------------------------------------------------------------------------ printing

def _atomic_str(f: Formula) -> str:
    if isinstance(f, Atom):
        return f.name
    if isinstance(f, Pred):
        if len(f.args) == 1:
            return f.name + str(f.args[0])
        return f"{f.name}({_join_terms(f.args)})"
    if isinstance(f, Eq):
        return f"{f.left}={f.right}"
    raise TypeError(f)


def official(f: Formula) -> str:
    """Official notation: every binary connective has its own pair of parentheses."""
    prefix = []                      # a run of ∼ and quantifiers is walked in a loop, not by recursion
    while isinstance(f, (Not, Quant)):
        prefix.append(NOT if isinstance(f, Not) else f.q + f.var)
        f = f.sub
    if isinstance(f, (Atom, Pred, Eq)):
        body = _atomic_str(f)
    else:
        body = f"({official(f.left)} {f.op} {official(f.right)})"
    return "".join(prefix) + body


def informal(f: Formula) -> str:
    """Informal notation with every parenthesis removed that the conventions allow."""
    return _inf(f, top=True)


def _inf(f: Formula, top: bool = False) -> str:
    prefix = ""
    while isinstance(f, (Not, Quant)):
        prefix += NOT if isinstance(f, Not) else f.q + f.var
        f = f.sub
    if prefix:
        return prefix + _unit(f)
    if isinstance(f, (Atom, Pred, Eq)):
        return _atomic_str(f)
    if f.op in ARROWS:
        body = f"{_arrow_side(f.left)} {f.op} {_arrow_side(f.right)}"
    else:
        # a run of one connective groups to the left, so only the left side may stay bare
        left = _inf(f.left) if isinstance(f.left, Bin) and f.left.op == f.op else _unit(f.left)
        body = f"{left} {f.op} {_unit(f.right)}"
    return body


def _unit(f: Formula) -> str:
    """A formula as a single unit: binary formulas get their parentheses."""
    return f"({_inf(f)})" if isinstance(f, Bin) else _inf(f)


def _arrow_side(f: Formula) -> str:
    if isinstance(f, Bin) and f.op in ARROWS:
        return f"({_inf(f)})"
    return _inf(f)


def show(f: Formula) -> str:
    """The form used on screen: informal notation."""
    return informal(f)


# ------------------------------------------------------------------ classification

def normalise(text: str) -> str:
    """The text with standard symbols, round brackets and the spacing of `official`."""
    parts = []
    for kind, val, _ in tokenize(text):
        parts.append(f" {val} " if kind == "sym" and val in BINARY else val)
    return "".join(parts).replace("  ", " ").strip()


def classify(text: str) -> tuple[str, Formula | None, ParseError | None]:
    """'official', 'informal' or 'not well formed', as in Unit 2."""
    f, err = try_parse(text)
    if f is None:
        return "not well formed", None, err
    if normalise(text) == normalise(official(f)):
        return "official", f, None
    return "informal", f, None


# ------------------------------------------------------------------------- helpers

def main_connective(f: Formula) -> str | None:
    """The main connective (or quantifier) of a formula; None for an atomic formula."""
    if isinstance(f, Not):
        return NOT
    if isinstance(f, Bin):
        return f.op
    if isinstance(f, Quant):
        return f.q
    return None


def subformulas(f: Formula) -> Iterator[Formula]:
    """Every subformula, smallest first, each once."""
    seen: list[Formula] = []
    known: set = set()
    stack = [(f, False)]             # explicit stack: no recursion, however deep the formula
    while stack:
        g, children_done = stack.pop()
        if children_done:
            if g not in known:
                known.add(g)
                seen.append(g)
        else:
            stack.append((g, True))
            if isinstance(g, (Not, Quant)):
                stack.append((g.sub, False))
            elif isinstance(g, Bin):
                stack.append((g.right, False))
                stack.append((g.left, False))
    return iter(seen)


class Occurrence(NamedTuple):
    """One occurrence of a connective or quantifier: the subformula it is the main connective of, and
    its place (1, 2, 3 ...) among all the connectives of the sentence counted left to right as the
    sentence is displayed."""
    formula: Formula
    index: int


def numbered_occurrences(f: Formula) -> list[Occurrence]:
    """Every occurrence of a connective or quantifier, innermost first and left to right (the order
    of the truth-table columns), each with its left-to-right place in the displayed sentence. A
    repeated subformula appears once for each place it stands. The last item is f itself (unless f
    is atomic, which has none). The place follows the printed order, in which ∼ and a quantifier
    stand before what they apply to and a binary connective between its two sides."""
    out: list[Occurrence] = []
    counter = 0
    stack: list = [(f, "enter", None)]            # explicit stack: no recursion, however deep
    while stack:
        g, step, slot = stack.pop()
        if step == "enter":
            if isinstance(g, (Atom, Pred, Eq)):
                continue
            slot = [g, 0]
            if isinstance(g, Bin):
                stack.append((g, "post", slot))
                stack.append((g.right, "enter", None))
                stack.append((g, "mid", slot))
                stack.append((g.left, "enter", None))
            else:
                counter += 1
                slot[1] = counter
                stack.append((g, "post", slot))
                stack.append((g.sub, "enter", None))
        elif step == "mid":
            counter += 1
            slot[1] = counter
        else:
            out.append(Occurrence(slot[0], slot[1]))
    return out


def connective_occurrences(f: Formula) -> list[Formula]:
    """Every occurrence of a connective or quantifier, innermost first and left to right, so a
    repeated subformula appears once for each place it stands. The last item is f itself (unless
    f is atomic, which has none). numbered_occurrences adds each one's place in the sentence."""
    return [o.formula for o in numbered_occurrences(f)]


def sentence_letters(f: Formula) -> list[str]:
    """The sentence letters of a formula in alphabetical order."""
    return sorted({g.name for g in subformulas(f) if isinstance(g, Atom)})


def is_sentential(f: Formula) -> bool:
    return all(isinstance(g, (Atom, Not, Bin)) for g in subformulas(f))


def negation_of(f: Formula) -> Formula:
    return Not(f)


def is_negation_of(a: Formula, b: Formula) -> bool:
    """True when a is literally the negation of b."""
    return isinstance(a, Not) and a.sub == b


def contradictory(a: Formula, b: Formula) -> bool:
    """True when one formula is literally the negation of the other."""
    return is_negation_of(a, b) or is_negation_of(b, a)


# ------------------------------------------------------------ variables and binding

def term_variables(t: Term) -> Iterator[str]:
    """The variables in a term, left to right (with repeats)."""
    if isinstance(t, Var):
        yield t.name
    elif isinstance(t, Op):
        for s in t.args:
            yield from term_variables(s)


def _atom_terms(f: Formula) -> tuple:
    if isinstance(f, Pred):
        return f.args
    if isinstance(f, Eq):
        return (f.left, f.right)
    return ()


def free_variables(f: Formula) -> list[str]:
    """The variables that have a free occurrence in f (not bound by any quantifier; rules_spec §2),
    alphabetical. A sentence is a formula with none."""
    found: set[str] = set()
    stack = [(f, frozenset())]          # explicit stack: no recursion, however deep
    while stack:
        g, bound = stack.pop()
        if isinstance(g, Quant):
            stack.append((g.sub, bound | {g.var}))
        elif isinstance(g, Not):
            stack.append((g.sub, bound))
        elif isinstance(g, Bin):
            stack.append((g.left, bound))
            stack.append((g.right, bound))
        else:
            for t in _atom_terms(g):
                found.update(v for v in term_variables(t) if v not in bound)
    return sorted(found)


def is_sentence(f: Formula) -> bool:
    """A well-formed formula with no free variables (L [k8h-dH5hkVw 23:30])."""
    return not free_variables(f)


def alpha_equal(a: Formula, b: Formula) -> bool:
    """True when a and b are the same formula apart from the letters of their bound variables:
    ∀x(Fx → Gx) and ∀y(Fy → Gy) are alpha-equal; ∀x∃yL(xy) and ∀y∃xL(xy) are too, but
    ∀x∃yL(xy) and ∀x∃yL(yx) are not. Free variables must be the same letters."""
    return _alpha(a, b, {}, {}, [0])


def _alpha(a, b, env_a: dict, env_b: dict, counter: list) -> bool:
    while isinstance(a, Not) and isinstance(b, Not):
        a, b = a.sub, b.sub
    if type(a) is not type(b):
        return False
    if isinstance(a, Atom):
        return a.name == b.name
    if isinstance(a, Pred):
        return a.name == b.name and len(a.args) == len(b.args) and \
            all(_alpha_term(s, t, env_a, env_b) for s, t in zip(a.args, b.args))
    if isinstance(a, Eq):
        return _alpha_term(a.left, b.left, env_a, env_b) and _alpha_term(a.right, b.right, env_a, env_b)
    if isinstance(a, Bin):
        return a.op == b.op and _alpha(a.left, b.left, env_a, env_b, counter) and \
            _alpha(a.right, b.right, env_a, env_b, counter)
    if isinstance(a, Quant):
        if a.q != b.q:
            return False
        counter[0] += 1                       # one fresh binder number for this pair of quantifiers
        return _alpha(a.sub, b.sub, {**env_a, a.var: counter[0]}, {**env_b, b.var: counter[0]}, counter)
    return False


def _alpha_term(s: Term, t: Term, env_a: dict, env_b: dict) -> bool:
    if type(s) is not type(t):
        return False
    if isinstance(s, Var):
        bs, bt = env_a.get(s.name), env_b.get(t.name)
        if bs is None and bt is None:
            return s.name == t.name               # both free: the same letter
        return bs == bt                           # both bound by the same pair of quantifiers
    if isinstance(s, Name):
        return s.name == t.name
    return s.name == t.name and len(s.args) == len(t.args) and \
        all(_alpha_term(x, y, env_a, env_b) for x, y in zip(s.args, t.args))
