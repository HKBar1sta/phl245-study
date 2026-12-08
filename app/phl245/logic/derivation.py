"""Checking a sentential derivation line by line (Unit 4).

The checker follows research/rules_spec.md sections 3 to 5. It only checks what the student wrote:
it never produces a line of a proof. Each line is a show line, a formula with a justification, or a
line with no formula that only closes the current show.

A justification is read left to right as citations and rule names, then an optional closing:
    2 pr1 mp          modus ponens from line 2 and premise 1
    pr3               premise 3 written out on a line (the same as pr3 r)
    pr                the textbook's premise line: the sentence is one of the premises
    6 s 9 mp          simplification from 6, then modus ponens with that result and line 9
    2 add pr3 mp      addition on line 2, then modus ponens with premise 3 (textbook ch2 §6)
    3 6 dn mt         line 3 waits while dn turns line 6 round; then mt (lecturer's board)
    16 s 18 id        simplification from 16; this line and line 18 then close the show by id
    ass cd            assumption for a conditional derivation
and on a line with no formula:   9 dd   |   7 cd   |   5 6 id   |   13 r 9 r id

Several rules on one line are decoded by a small search (see `_Chain`): each citation puts its
sentence into a pool, each rule takes as many sentences out of the pool as it needs (any of them) and
puts its result back, and at the end the pool must hold exactly the line's sentence. Every step is a
rule applied to available sentences, so whatever the search accepts follows from the lines cited.

Predicate logic (Units 6 and 8; rules_spec §6, §6a; the rules themselves are in quantifier.py) is
switched on when a premise or the conclusion is not sentential, so a sentential problem is checked
exactly as before. Then the rules ui, eg, ei, qn and av and the closing ud are known:
    pr1 ui   pr1 ui/a   pr2 ui/a(i)   pr 3 ui ui   3 ui dn   22 ui 25 id   2 ui/b(i)
    3 eg     12 eg dd   8 eg 13 id    pr1 ei     pr2 ei/i   2 qn          4 av
    6 ud  (a line with no formula: line 6 is the show line's body, with the same variable)
ei stands alone on its line (one citation, the rule, at most /variable), so that two instantiations
can never share a variable. A line with no formula may also carry quantifier rules before dd, cd or ud
(Logic 2010's "8 eg dd", F OROAXl9ND00): the line then stands for the sentence the closing needs.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from itertools import combinations, permutations

from . import quantifier as qr
from .syntax import (ALL, AND, IFF, IMP, OR, Bin, Eq, Formula, Not, Op, ParseError, Pred, Quant,
                     VARIABLE_LETTERS, free_variables, is_sentential, parse, show, subformulas)

BASIC = ("mp", "mt", "dn", "r", "s", "adj", "add", "mtp", "bc", "cb")
DERIVED = ("nc", "nb", "dm", "sc", "cdj")
CLOSINGS = ("dd", "cd", "id")
RULE_NAMES = {
    "mp": "modus ponens", "mt": "modus tollens", "dn": "double negation", "r": "repetition",
    "s": "simplification", "adj": "adjunction", "add": "addition", "mtp": "modus tollendo ponens",
    "bc": "biconditional to conditional", "cb": "conditionals to biconditional",
    "nc": "negation of conditional", "nb": "negation of biconditional", "dm": "De Morgan",
    "sc": "separation of cases", "cdj": "conditional as disjunction",
    "ui": "universal instantiation", "eg": "existential generalization",
    "ei": "existential instantiation", "qn": "quantifier negation", "av": "alphabetic variance",
}
# Predicate logic (only when the problem is not sentential). qn and av are derived rules (problem 8
# of F cR6P2O6bFlI: "the DERIVED RULES: CDJ, DM, NC, NB, SC, QN, and AV").
QUANTIFIER_RULES = ("ui", "eg", "ei", "qn", "av")
QDERIVED = ("qn", "av")
QARITY = {rule: (1,) for rule in QUANTIFIER_RULES}
TERMED = ("ui", "ei")                 # the rules that may name their term: ui/a, ei/i
ARITY = {"mp": (2,), "mt": (2,), "dn": (1,), "r": (1,), "s": (1,), "adj": (2,), "add": (1,),
         "mtp": (2,), "bc": (1,), "cb": (2,), "nc": (1,), "nb": (1,), "dm": (1,), "sc": (2, 3),
         "cdj": (1,)}
# sl / sr: simplification to the left / right conjunct, as the lecturer writes it (board of video
# UvNOZhH0p2Q; rule slide in 00HLGCZdYiQ)
ALIASES = {"simp": "s", "rep": "r", "repeat": "r", "demorgan": "dm"}
SIDED = {"sl": "s", "sr": "s"}

# Limits on one line, so that the search for a reading of a combined line stays small.
MAX_RULES = 8
MAX_CITATIONS = 12
MAX_STATES = 20_000
MAX_MESSAGE = 600                # a message longer than this is cut (it may list long sentences)
MID_Q_SIZE = 150                 # symbols in a line's sentences beyond which eg or av mid-line is not tried
MID_AV_FRESH = 2                 # letters new to the line that an av before the last rule may use
MAX_WORK = 10_000               # rule applications tried while reading one line (see chain_notes)
MAX_JUSTIFICATION = 300          # characters
MAX_DIGITS = 6                   # a citation longer than this is no line of any derivation here


@dataclass
class Options:
    """What the checker allows. The defaults follow the lectures where they and the textbook differ."""
    rules: str = "all"                 # "basic": the ten basic rules only; "all": the five derived rules too
    combined: bool = True              # several rules on one line (6 s 9 mp)
    # The lecturer writes "ACD" after other lines (CD Example 2, video 6OoV1YyMP-Y at 32:30-35:30);
    # the textbook wants it right after the show line (rules_spec section 8, row 4).
    assumption_right_after_show: bool = False
    # A problem may switch an assumption off, as Logic 2010's "ASS ID has been disabled for this
    # problem" (Deriv 1.0003, research/frames/HDmCo9bbWpA.md section 2).
    allow_ass_id: bool = True
    allow_ass_cd: bool = True
    # The textbook's eight qn cases (double negation lumped in); the lectures allow only the four
    # literal forms (rules_spec §8 row 2), so this is off unless a problem asks for it.
    qn_textbook: bool = False


def _arity(rule: str) -> tuple:
    return ARITY[rule] if rule in ARITY else QARITY[rule]


@dataclass
class LineResult:
    number: int
    kind: str = "line"                 # show | line | close | blank
    formula: Formula | None = None
    ok: bool = True
    message: str = ""                  # why the line is wrong
    note: str = ""                     # a remark on a correct line
    depth: int = 0                     # how many uncancelled shows the line sits under when written
    closes: int | None = None          # number of the show line this line cancels


@dataclass
class Report:
    lines: list[LineResult] = field(default_factory=list)
    complete: bool = False
    message: str = ""
    cancelled: set[int] = field(default_factory=set)   # show lines that were cancelled
    boxed: set[int] = field(default_factory=set)       # lines inside a closed box

    @property
    def ok(self) -> bool:
        return all(line.ok for line in self.lines)


class Bad(Exception):
    """A line that does not follow the rules; the message is shown to the student."""


# --------------------------------------------------------------------------- the rules

def neg(f: Formula) -> Formula:
    return Not(f)


def _is(f: Formula, op: str) -> bool:
    return isinstance(f, Bin) and f.op == op


def rule_results(rule: str, inputs: list[Formula]) -> set[Formula]:
    """Everything the rule gives from these inputs, in this order. Not for 'add' (unbounded)."""
    out: set[Formula] = set()
    if rule == "r":
        (a,) = inputs
        out.add(a)
    elif rule == "dn":
        (a,) = inputs
        out.add(Not(Not(a)))
        if isinstance(a, Not) and isinstance(a.sub, Not):
            out.add(a.sub.sub)
    elif rule == "s":
        (a,) = inputs
        if _is(a, AND):
            out.update((a.left, a.right))
    elif rule == "bc":
        (a,) = inputs
        if _is(a, IFF):
            out.update((Bin(IMP, a.left, a.right), Bin(IMP, a.right, a.left)))
    elif rule == "mp":
        a, b = inputs
        if _is(a, IMP) and a.left == b:
            out.add(a.right)
    elif rule == "mt":
        a, b = inputs
        if _is(a, IMP) and b == Not(a.right):
            out.add(Not(a.left))
    elif rule == "adj":
        a, b = inputs
        out.add(Bin(AND, a, b))
    elif rule == "mtp":
        a, b = inputs
        if _is(a, OR):
            if b == Not(a.left):
                out.add(a.right)
            if b == Not(a.right):
                out.add(a.left)
    elif rule == "cb":
        a, b = inputs
        if _is(a, IMP) and _is(b, IMP) and a.left == b.right and a.right == b.left:
            out.add(Bin(IFF, a.left, a.right))
    elif rule == "nc":
        (a,) = inputs
        if isinstance(a, Not) and _is(a.sub, IMP):
            out.add(Bin(AND, a.sub.left, Not(a.sub.right)))
        if _is(a, AND) and isinstance(a.right, Not):
            out.add(Not(Bin(IMP, a.left, a.right.sub)))
    elif rule == "nb":
        (a,) = inputs
        if isinstance(a, Not) and _is(a.sub, IFF):
            out.add(Bin(IFF, a.sub.left, Not(a.sub.right)))
        if _is(a, IFF) and isinstance(a.right, Not):
            out.add(Not(Bin(IFF, a.left, a.right.sub)))
    elif rule == "dm":
        (a,) = inputs
        for op, other in ((AND, OR), (OR, AND)):
            if isinstance(a, Not) and _is(a.sub, op):                   # ∼(φ∧ψ) ⇒ ∼φ∨∼ψ
                out.add(Bin(other, Not(a.sub.left), Not(a.sub.right)))
            if _is(a, op) and isinstance(a.left, Not) and isinstance(a.right, Not):
                out.add(Not(Bin(other, a.left.sub, a.right.sub)))       # ∼φ∨∼ψ ⇒ ∼(φ∧ψ)
            if _is(a, op):                                              # φ∧ψ ⇒ ∼(∼φ∨∼ψ)
                out.add(Not(Bin(other, Not(a.left), Not(a.right))))
            if (isinstance(a, Not) and _is(a.sub, op) and isinstance(a.sub.left, Not)
                    and isinstance(a.sub.right, Not)):                  # ∼(∼φ∨∼ψ) ⇒ φ∧ψ
                out.add(Bin(other, a.sub.left.sub, a.sub.right.sub))
    elif rule == "cdj":
        (a,) = inputs
        if _is(a, IMP):
            out.add(Bin(OR, Not(a.left), a.right))
            if isinstance(a.left, Not):
                out.add(Bin(OR, a.left.sub, a.right))
        if _is(a, OR):
            out.add(Bin(IMP, Not(a.left), a.right))
            if isinstance(a.left, Not):
                out.add(Bin(IMP, a.left.sub, a.right))
    elif rule == "sc":
        if len(inputs) == 3:
            a, b, c = inputs
            if (_is(a, OR) and _is(b, IMP) and _is(c, IMP) and b.left == a.left
                    and c.left == a.right and b.right == c.right):
                out.add(b.right)
        elif len(inputs) == 2:
            a, b = inputs
            if _is(a, IMP) and _is(b, IMP) and b.left == Not(a.left) and a.right == b.right:
                out.add(a.right)
    else:
        raise ValueError(rule)
    return out


def all_results(rule: str, inputs: list[Formula]) -> set[Formula]:
    """The rule applied to the inputs in any order (the order of citations does not matter)."""
    out: set[Formula] = set()
    for order in set(permutations(inputs)):
        out |= rule_results(rule, list(order))
    return out


def rule_gives(rule: str, inputs: list[Formula], target: Formula) -> bool:
    if rule == "add":
        (a,) = inputs
        return _is(target, OR) and a in (target.left, target.right)
    return target in all_results(rule, inputs)


def lecture_note(rule: str, source: Formula, target: Formula) -> str:
    """A remark where the textbook allows a form the lecturer does not teach (rules_spec section 8)."""
    if rule == "dm":
        taught = isinstance(source, Not) and isinstance(source.sub, Bin) and source.sub.op in (AND, OR)
        if not (taught and target == Bin(OR if source.sub.op == AND else AND,
                                         Not(source.sub.left), Not(source.sub.right))):
            return ("Accepted as a textbook form of De Morgan. The lectures teach only: distribute "
                    "the negation, then flip the connective.")
    if rule == "nb" and not isinstance(source, Not):
        return ("Accepted as the textbook's reverse direction of nb. The lectures state only "
                "∼(φ ↔ ψ) to φ ↔ ∼ψ.")
    return ""


# ------------------------------------------------------------------ reading a justification

@dataclass
class Step:
    refs: list            # ints (line numbers) and ('pr', n)
    rule: str             # a rule, 'ass cd', 'ass id', a closing, or 'pr' (a premise written out)
    side: str = ""        # 'sl' or 'sr' when simplification names its side


@dataclass
class Parsed:
    """One reading of a justification."""
    seq: list = field(default_factory=list)     # ('cite', ref) and ('rule', name, side), left to right
    closing: str | None = None                  # dd, cd or id
    closing_refs: list = field(default_factory=list)   # citations between the last rule and the closing
    assumption: str | None = None               # 'ass cd' or 'ass id'
    written: object = None                      # ('pr', n): premise n written out on its own
    bare_pr: bool = False                       # the textbook's bare "pr"
    brought: list = field(default_factory=list) # after a bare "pr": lines repeated in for the closing ("pr 2 r id")


_TOKEN = re.compile(r"\s*(?:(pr|p|premise)(\s*)(\d+)|(\d+)|([a-z]+))", re.I)


def _number(digits: str) -> int:
    if len(digits) > MAX_DIGITS:
        raise Bad(f"“{digits[:8]}…” is not the number of any line or premise")
    return int(digits)


_TERM_HINT = ("after / comes the term, in lowercase letters: a name, a variable or an operation term, "
              "as in ui/a, ui/b(i) or ei/j")


def _slash_term(text: str, pos: int) -> tuple:
    """Read the term after a "/" at text[pos] (ui/a, ui/b(a(i)), ei/j). Returns (term, next pos)."""
    i = pos + 1
    while i < len(text) and text[i].isspace():
        i += 1
    start = i
    if i < len(text) and text[i].isalpha():
        i += 1
        j = i
        while j < len(text) and text[j].isspace():
            j += 1
        if j < len(text) and text[j] in "([‹":
            depth, i = 0, j
            while i < len(text):
                if text[i] in "([‹":
                    depth += 1
                elif text[i] in ")]›":
                    depth -= 1
                    if depth == 0:
                        i += 1
                        break
                i += 1
    raw = text[start:i]
    if not raw or not raw[0].islower():
        raise Bad(_TERM_HINT)
    try:
        f = parse("F" + raw)                # a one-place predicate around it: F b(i)
    except ParseError:
        raise Bad(_TERM_HINT) from None
    if not isinstance(f, Pred) or len(f.args) != 1:
        raise Bad(_TERM_HINT)
    return f.args[0], i


def _size(f) -> int:
    """Symbols in a formula, terms counted to their depth (a cost measure)."""
    def tsize(t):
        return 1 + sum(tsize(x) for x in t.args) if isinstance(t, Op) else 1
    if isinstance(f, Pred):
        return 1 + sum(tsize(t) for t in f.args)
    if isinstance(f, Eq):
        return 1 + tsize(f.left) + tsize(f.right)
    if isinstance(f, Not):
        return 1 + _size(f.sub)
    if isinstance(f, Bin):
        return 1 + _size(f.left) + _size(f.right)
    if isinstance(f, Quant):
        return 2 + _size(f.sub)
    return 1


def _outside_terms(text: str) -> str:
    """Commas and full stops become spaces (3, 4 mp; 3 EG.), except inside a "/term", whose own
    characters the term parser must see as typed (ui/b(a,,i) and ui/b.(ai) are not b(ai))."""
    out, depth, in_term = [], 0, False
    for k, c in enumerate(text):
        if c == "/":
            in_term, depth = True, 0
        elif in_term:
            if c in "([‹":
                depth += 1
            elif c in ")]›":
                depth -= 1
                if depth <= 0:
                    out.append(c)
                    in_term = False
                    continue
            elif depth == 0 and not (c.isalnum() or c.isspace()):
                # punctuation straight before a bracket stays: the term parser then refuses it
                # (so does a run of it: b..(ai) and b,. (ai) are not b(ai) either)
                if not (c in ",." and text[k + 1:].lstrip(" \t,.")[:1] in ("(", "[", "‹")):
                    in_term = False
        if not in_term and c in ",.":
            c = " "
        out.append(c)
    return "".join(out)


def _tokens(text: str, quantifiers: bool = False) -> list[list]:
    """The token list of each reading of the justification, the usual reading first. A justification
    that starts "pr 4" (with a space) also has the textbook reading: bare "pr", then line 4. With
    quantifiers, "/term" after a rule is a token ("term", the term)."""
    if len(text) > MAX_JUSTIFICATION:
        raise Bad(f"the justification is longer than {MAX_JUSTIFICATION} characters")
    text = (_outside_terms(text) if quantifiers else text.replace(",", " ").replace(".", " ")).strip()
    tokens: list = []
    spaced_first = False
    pos = 0
    while pos < len(text):
        while pos < len(text) and text[pos].isspace():
            pos += 1
        if quantifiers and pos < len(text) and text[pos] == "/":
            term, pos = _slash_term(text, pos)
            tokens.append(("term", term))
            continue
        if pos >= len(text):
            break
        m = _TOKEN.match(text, pos)
        if not m:
            raise Bad(f"I cannot read the justification at “{text[pos:].strip()[:20]}”")
        pos = m.end()
        if m.group(1):
            n = _number(m.group(3))
            if not tokens and m.group(2) and m.group(1).lower() in ("pr", "premise"):
                spaced_first = True
            tokens.append(("pr", n))
        elif m.group(4):
            tokens.append(_number(m.group(4)))
        else:
            tokens.append(m.group(5).lower())
    readings = [tokens]
    if spaced_first:
        readings.append(["pr", tokens[0][1]] + tokens[1:])
    return readings


def _parse_tokens(tokens: list, quantifiers: bool = False) -> Parsed:
    items: list = []
    i = 0
    while i < len(tokens):
        tok = tokens[i]
        i += 1
        if isinstance(tok, tuple) and tok[0] == "term":
            raise Bad("a term after / belongs right after ui or ei (pr1 ui/a, 3 ei/j)")
        if not isinstance(tok, str):
            items.append(("cite", tok))
            continue
        word = ALIASES.get(tok, tok)
        side = word if word in SIDED else ""
        word = SIDED.get(word, word)
        if word in ("ass", "assume", "assumption") and i < len(tokens) and tokens[i] in ("cd", "id"):
            items.append(("ass", "ass " + tokens[i]))
            i += 1
        elif word in ("acd", "aid"):
            items.append(("ass", "ass " + word[1:]))
        elif word in ("pr", "premise"):
            items.append(("barepr",))
        elif word == "p":
            raise Bad("say which premise: pr1, pr2, …")
        elif word in CLOSINGS or (quantifiers and word == "ud"):
            items.append(("close", word))
        elif word in ARITY:
            items.append(("rule", word, side))
        elif quantifiers and word in QARITY:
            if i < len(tokens) and isinstance(tokens[i], tuple) and tokens[i][0] == "term":
                if word not in TERMED:
                    raise Bad(f"only ui and ei name a term after /; {word} does not")
                side = tokens[i]                 # ("term", the term): ui/a, ei/j
                i += 1
            items.append(("rule", word, side))
        else:
            raise Bad(f"“{tok[:20]}” is not a rule I know")
    if not items:
        raise Bad("every line that is not a show line needs a justification")
    out = Parsed()
    if any(it[0] == "ass" for it in items):
        if len(items) > 1:
            raise Bad("an assumption stands alone on its line")
        out.assumption = items[0][1]
        return out
    if sum(1 for it in items if it == ("close", "ud")) > 1:
        # the textbook's "2 ud ud ud" (rules_spec §8 row 9): the lectures do one ud per show line
        raise Bad("one ud closes one show line: give each universal its own show line and close each "
                  "with its own ud (“you need to do each Universal derivation set up separately”)")
    if any(it[0] == "close" for it in items[:-1]):
        raise Bad("a closing (dd, cd, id) comes last in the justification" if not quantifiers else
                  "a closing (dd, cd, id, ud) comes last in the justification")
    if items[-1][0] == "close":
        out.closing = items.pop()[1]
    if any(it[0] == "barepr" for it in items):
        if items[0][0] != "barepr" or any(it[0] == "barepr" for it in items[1:]):
            raise Bad("say which premise: pr1, pr2, …")
        tail = items[1:]
        while (out.closing is not None and len(tail) >= 2 and tail[-1] == ("rule", "r", "")
               and tail[-2][0] == "cite"):       # "pr 2 r id": line 2 is repeated in for the closing
            out.brought.insert(0, tail[-2][1])
            tail = tail[:-2]
        if any(it[0] != "cite" for it in tail):
            raise Bad("say which premise: pr1, pr2, …")
        if out.closing is None and tail:
            raise Bad("the justification ends with line numbers but no rule")
        out.bare_pr = True
        out.closing_refs = [it[1] for it in tail]
        return out
    last = max((k for k, it in enumerate(items) if it[0] == "rule"), default=-1)
    trailing = [it[1] for it in items[last + 1:]]
    out.seq = items[:last + 1]
    if out.closing is not None:
        out.closing_refs = trailing
    elif trailing:
        if last == -1 and len(trailing) == 1 and isinstance(trailing[0], tuple):
            out.written = trailing[0]          # "pr3" alone: the premise written out on a line
        else:
            raise Bad("the justification ends with line numbers but no rule")
    if out.closing is None and not out.seq and out.written is None:
        raise Bad("every line that is not a show line needs a justification")
    return out


def read_justification(text: str, quantifiers: bool = False) -> list[Step]:
    """The usual reading of a justification as steps (citations, then the rule that follows them).
    With quantifiers, a step of ui or ei may carry its term in `side` as ("term", term)."""
    p = _parse_tokens(_tokens(text, quantifiers)[0], quantifiers)
    if p.assumption:
        return [Step([], p.assumption)]
    if p.written is not None:
        return [Step([p.written], "pr")]
    if p.bare_pr:
        steps = [Step([], "pr")] + [Step([n], "r") for n in p.brought]
    else:
        steps, refs = [], []
        for it in p.seq:
            if it[0] == "cite":
                refs.append(it[1])
            else:
                steps.append(Step(refs, it[1], it[2]))
                refs = []
    if p.closing:
        steps.append(Step(list(p.closing_refs), p.closing))
    return steps


# ------------------------------------------------------------------ several rules on one line

class _TooMany(Exception):
    pass


EI_ALONE = ("ei stands alone on its line: cite the one existential line it instantiates, then ei "
            "(3 ei, or 3 ei/j), with no other rule and no closing on the same line")


def _rule_label(rule: str, side="") -> str:
    if isinstance(side, tuple):                       # ui/a, ei/j
        return f"{rule}/{side[1]} ({RULE_NAMES[rule]})"
    if side:
        return f"{side} (simplification to the {'left' if side == 'sl' else 'right'} conjunct)"
    return f"{rule} ({RULE_NAMES[rule]})"


def chain_notes(seq: list, target: Formula, textbook_qn: bool = False) -> tuple[str, ...]:
    """Check one reading of a line's rules. `seq` holds ('cite', formula) and ('rule', name, side)
    left to right. Each citation puts its sentence into a pool; each rule takes as many sentences from
    the pool as it needs, in any choice and order, and puts its result back; at the end the pool must
    hold exactly `target`. Returns the lecture notes along the way with the fewest notes; raises Bad.
    A quantifier rule (ui, eg, qn, av) in the middle of a line may give only what quantifier.candidates
    allows (terms, existentials and letters that occur in the line's sentences); as the last rule it
    must give the line's sentence itself.
    """
    rules = [it for it in seq if it[0] == "rule"]
    cites = [it[1] for it in seq if it[0] == "cite"]
    if len(rules) > MAX_RULES:
        raise Bad(f"at most {MAX_RULES} rules may be combined on one line; split this line")
    if len(cites) > MAX_CITATIONS:
        raise Bad(f"at most {MAX_CITATIONS} lines may be cited on one line; split this line")
    if any(it[1] == "ei" for it in rules):
        raise Bad(EI_ALONE)
    last_rule = max(k for k, it in enumerate(seq) if it[0] == "rule")
    names: dict = {}

    def key(f):
        if f not in names:
            names[f] = show(f)
        return names[f]

    parts = [g for f in cites + [target] for g in subformulas(f)]
    quantified = any(it[1] in QARITY for it in rules)
    if quantified:                                    # what a quantifier rule may give mid-line
        # terms ui may put mid-line: those of the line's sentences, and any written after a slash
        written = {it[2][1] for it in rules if it[2] and it[2][0] == "term"}
        q_terms = sorted({t for f in cites + [target] for t in qr.formula_terms(f)} | written, key=str)
        q_letters = sorted({v for f in cites + [target] for v in qr.all_variables(f)}
                           | {v for t in written for v in qr.term_variables(t)})
        # an av before the last rule may need a letter that no sentence of the line has: from ∀xFx,
        # `pr1 av ui/a` passes through ∀zFz. Which new letter it is makes no difference to what the
        # rest of the line can give, so two letters that are new to the line are offered (two, so
        # that two such intermediate sentences can differ); every result is still checked by av_result
        if any(it[1] == "av" for it in rules[:-1]):
            q_letters += [v for v in VARIABLE_LETTERS if v not in q_letters][:MID_AV_FRESH]
        # an existential eg may build mid-line: one that occurs in a sentence of the line, or in an
        # instance (to a term of the line) of a quantified one, so that eg eg can build ∃x∃yφ from
        # the inside out; every candidate is still checked by eg_check
        # (built only when an eg stands before the last rule, and its cost counts against the budget)
        exists = {g for g in parts if isinstance(g, Quant) and g.q != ALL}
        mid_eg = any(it[1] == "eg" for it in rules[:-1])
        if (mid_eg or any(it[1] == "av" for it in rules[:-1])) and \
                sum(_size(f) for f in cites + [target]) > MID_Q_SIZE:
            # building and sorting the candidates for sentences this long costs more than the search
            # budget is meant to allow (review gate 3k, finding 3)
            raise Bad("these sentences are too long for the checker to try eg or av in the middle of a "
                      "line; put each rule on a line of its own")
        if mid_eg:
            quants = [g for g in parts if isinstance(g, Quant)]
            if len(quants) * len(q_terms) > MAX_WORK // 10:
                raise Bad("this line can be read in too many ways for the checker; split it over more lines")
            for g in quants:
                for t in q_terms:
                    exists.update(h for h in subformulas(qr.substitute(g.sub, g.var, t))
                                  if isinstance(h, Quant) and h.q != ALL)
            # a qn after that eg starts from an existential that the line may show only in its qn form
            # (`pr1 eg qn` gives ∼∀yFy from ∼Fa by way of ∃y∼Fy)
            if any(a[1] == "eg" and b[1] == "qn" for n, a in enumerate(rules[:-1]) for b in rules[n + 1:]):
                for g in parts:
                    exists.update(h for h in qr.qn_results(g, textbook_qn)
                                  if isinstance(h, Quant) and h.q != ALL)
            # an av after that eg may rename the existential's variable (`pr1 eg av` gives ∃yFy from
            # Fa by way of ∃zFz): offer each existential under every letter av could have started from
            av_after_eg = any(a[1] == "eg" and b[1] == "av"
                              for n, a in enumerate(rules[:-1]) for b in rules[n + 1:])
            if av_after_eg:
                letters = sorted(set(q_letters)
                                 | set([v for v in VARIABLE_LETTERS if v not in q_letters][:MID_AV_FRESH]))
                if len(exists) * len(letters) > MAX_WORK // 10:
                    raise Bad("this line can be read in too many ways for the checker; split it over more lines")
                for g in list(exists):
                    for v in letters:
                        h = qr.av_result(g, v)
                        if h is not None:
                            exists.add(h)
        q_exists = sorted(exists, key=key) if mid_eg else []
    # what add may produce in the middle of a line: a disjunction that occurs in a sentence cited on
    # this line or in the line's own sentence (textbook ch2 §6: "2 add pr3 mp")
    disjunctions = sorted({g for g in parts if _is(g, OR)}, key=key)
    # adj may only build a conjunction that the rest of the line can use: one that occurs in the
    # line's sentence or in a cited sentence (it may be the antecedent of a cited conditional, or part
    # of the result), or that nc or dm would turn into a sentence there (pr1 pr2 adj nc)
    useful: set = set()
    for g in parts:
        if _is(g, AND):
            useful.add(g)
        elif isinstance(g, Not) and _is(g.sub, IMP):
            useful.add(Bin(AND, g.sub.left, Not(g.sub.right)))
        elif isinstance(g, Not) and _is(g.sub, OR):
            useful.add(Bin(AND, Not(g.sub.left), Not(g.sub.right)))
            if isinstance(g.sub.left, Not) and isinstance(g.sub.right, Not):
                useful.add(Bin(AND, g.sub.left.sub, g.sub.right.sub))
    skipped: dict = {}                  # index of an adj -> a conjunction it could build but that is no use
    work = 0

    def ordered(pool):
        return tuple(sorted(pool, key=key))

    memo: dict = {}
    stuck: dict = {}                    # index of a rule -> why it could not be applied there
    ends: set = set()                   # pools at the end that were not exactly the target

    q_memo: dict = {}

    def results(k: int, rule: str, side, inputs: tuple) -> list:
        nonlocal work
        if rule in QARITY:
            (a,) = inputs
            term = side[1] if side else None
            mkey = (rule, term, a, k == last_rule)
            if mkey not in q_memo:
                # the cost of working the choices out counts against the same work budget, in
                # proportion to the size of the sentence each choice rebuilds; charged before the work
                choices = 1 if k == last_rule else len(
                    [term] if rule == "ui" and term is not None else
                    q_terms if rule == "ui" else q_exists if rule == "eg" else q_letters)
                work += 1 + choices * (1 + _size(a) // 16)
                if work > MAX_WORK:
                    raise _TooMany
                if k == last_rule:
                    outs = [(target, "")] if qr.check(rule, a, target, term, textbook_qn) == "" else []
                else:
                    outs = [(o, "") for o in qr.candidates(rule, a, term, q_terms, q_letters, q_exists,
                                                           textbook_qn)]
                q_memo[mkey] = outs
            return q_memo[mkey]
        if rule == "add":
            (a,) = inputs
            if k == last_rule:
                outs = [target] if _is(target, OR) and a in (target.left, target.right) else []
            else:
                outs = [d for d in disjunctions if a in (d.left, d.right)]
            return [(o, "") for o in outs]
        out = []
        for o in sorted(all_results(rule, list(inputs)), key=key):    # a fixed order, whatever the hash seed
            if side and not any(_is(c, AND) and o == (c.left if side == "sl" else c.right) for c in inputs):
                continue
            if rule == "adj" and o not in useful:
                skipped.setdefault(k, o)
                continue
            note = lecture_note(rule, inputs[0], o) if len(inputs) == 1 else ""
            out.append((o, note))
        return out

    def best(k: int, pool: tuple):
        nonlocal work
        state = (k, pool)
        if state in memo:
            return memo[state]
        if len(memo) >= MAX_STATES:
            raise _TooMany
        memo[state] = None
        if k == len(seq):
            found = () if pool == (target,) else None
            if found is None:
                ends.add(pool)
        elif seq[k][0] == "cite":
            found = best(k + 1, ordered(pool + (seq[k][1],)))
        else:
            _kind, rule, side = seq[k]
            found = None
            applied = False
            for arity in _arity(rule):
                for chosen in combinations(range(len(pool)), arity):
                    work += 1
                    if work > MAX_WORK:
                        raise _TooMany
                    inputs = tuple(pool[j] for j in chosen)
                    rest = tuple(f for j, f in enumerate(pool) if j not in chosen)
                    for out, note in results(k, rule, side, inputs):
                        applied = True
                        sub = best(k + 1, ordered(rest + (out,)))
                        if sub is None:
                            continue
                        cand = tuple(dict.fromkeys(((note,) if note else ()) + sub))
                        if found is None or len(cand) < len(found):
                            found = cand
                        if not found:
                            break
                    if found == ():
                        break
                if found == ():
                    break
            if not applied:
                need = " or ".join(str(n) for n in _arity(rule))
                if k in skipped:
                    stuck[k] = (f"{_rule_label(rule, side)} would give {key(skipped[k])}, which does "
                                f"not occur in {show(target)} or in the lines cited")
                elif len(pool) < min(_arity(rule)):
                    stuck[k] = (f"{_rule_label(rule, side)} needs {need} sentence(s), but only "
                                f"{len(pool)} {'is' if len(pool) == 1 else 'are'} there at that point")
                elif len(pool) in _arity(rule):
                    stuck[k] = (f"{_rule_label(rule, side)} does not apply to "
                                f"{', '.join(show(f) for f in pool)}")
                else:
                    stuck[k] = f"{_rule_label(rule, side)} does not apply to any of the sentences there"
        memo[state] = found
        return found

    try:
        found = best(0, ())
    except _TooMany:
        raise Bad("this line can be read in too many ways for the checker; split it over more lines") from None
    if found is not None:
        return found
    def _explain_failure():
        """Raise Bad with the reason this reading of the line fails."""
        if len(rules) == 1 and seq[-1][0] == "rule":
            _kind, rule, side = seq[-1]
            if len(cites) not in _arity(rule):
                want = " or ".join(str(n) for n in _arity(rule))
                raise Bad(f"{rule} ({RULE_NAMES[rule]}) needs {want} line(s); it was given {len(cites)}")
            if rule in QARITY:
                reason = qr.check(rule, cites[0], target, side[1] if side else None, textbook_qn)
                if reason:
                    raise Bad(reason)
            raise Bad(f"{show(target)} does not follow by {_rule_label(rule, side)} from "
                      f"{', '.join(show(f) for f in cites)}")
        singles = sorted({p[0] for p in ends if len(p) == 1}, key=key)
        if singles:
            listed = " or ".join(show(f) for f in singles[:3])
            raise Bad(f"the steps on this line give {listed}, not {show(target)}")
        if ends:
            left = min(len(p) for p in ends)
            raise Bad(f"every line cited and every result must be used by a rule; here {left} sentences "
                      f"would be left at the end instead of one")
        if stuck:
            k = max(stuck)
            position = sum(1 for it in seq[:k + 1] if it[0] == "rule")
            raise Bad(f"rule {position} on this line: {stuck[k]}")
        raise Bad(f"the rules on this line do not give {show(target)} from the lines cited")

    if quantified and any(it[1] in QARITY and not (it[1] == "ui" and it[2]) for it in rules[:-1]):
        # the search above offers a quantifier rule in the middle of a line only a bounded choice of
        # results, so a failure here is not proof that the steps are wrong (review gate 3k, finding 2)
        try:
            _explain_failure()
        except Bad as err:
            raise Bad(f"{str(err).rstrip('.')}. If each step is right, put the rules on lines of their own: "
                      "in the middle of a line the checker tries a quantifier rule only with what "
                      "occurs on the line") from None
    _explain_failure()


# ------------------------------------------------------------------------------ checking

class _Checker:
    def __init__(self, premises: list[Formula], conclusion: Formula, opt: Options):
        self.premises = premises
        self.conclusion = conclusion
        self.opt = opt
        self.report = Report()
        self.formulas: dict[int, Formula] = {}   # line number -> formula (show lines included)
        self.shows: list[int] = []               # uncancelled show lines, innermost last
        self.is_show: set[int] = set()
        self.assumed: set[int] = set()           # show lines that already have their assumption
        self.done = False
        # predicate logic only when the problem needs it: a sentential problem is checked as before
        self.predicate = not all(is_sentential(f) for f in list(premises) + [conclusion])
        self.raw: list = []                      # the rows as given (run sets it)

    # -------------------------------------------------------------- state kept between lines
    def snapshot(self):
        r = self.report
        return (dict(self.formulas), list(self.shows), set(self.is_show), set(self.assumed),
                set(r.cancelled), set(r.boxed), self.done)

    def restore(self, snap) -> None:
        (self.formulas, self.shows, self.is_show, self.assumed, self.report.cancelled,
         self.report.boxed, self.done) = (dict(snap[0]), list(snap[1]), set(snap[2]), set(snap[3]),
                                          set(snap[4]), set(snap[5]), snap[6])

    def available(self, n: int, at: int) -> bool:
        r = self.report
        return (n in self.formulas and n < at and n not in r.boxed
                and not (n in self.is_show and n not in r.cancelled)
                and r.lines[n - 1].ok)

    def fetch(self, ref, at: int) -> Formula:
        if isinstance(ref, tuple):
            if not 1 <= ref[1] <= len(self.premises):
                raise Bad(f"there is no premise {ref[1]}")
            return self.premises[ref[1] - 1]
        if ref >= at or ref < 1:
            raise Bad(f"line {ref} is not an earlier line")
        if ref in self.is_show and ref not in self.report.cancelled:
            raise Bad(f"line {ref} is a show line that is not cancelled yet, so it cannot be used")
        if ref in self.report.boxed:
            raise Bad(f"line {ref} is inside a closed box, so it is no longer available")
        if ref not in self.formulas or not self.report.lines[ref - 1].ok:
            raise Bad(f"line {ref} cannot be used: it has no accepted formula")
        return self.formulas[ref]

    # -------------------------------------------------------------------------- closing
    def close(self, kind: str, plain: list, brought: list, own: Formula | None, at: int,
              res: LineResult) -> None:
        """Close the current show. `plain` are lines cited as they are, `brought` lines repeated in on
        this line ("8 r id"), `own` this line's own sentence."""
        if not self.shows:
            raise Bad("there is no uncancelled show line to close")
        target_line = self.shows[-1]
        goal = self.formulas[target_line]
        found = []
        for ref in plain:
            f = self.fetch(ref, at)
            if isinstance(ref, tuple):
                if kind in ("dd", "cd", "ud"):
                    # rules_spec §3 and §8 row 8: the completing line lies under the current show;
                    # only id has the exception that premises need no repeat
                    raise Bad(f"{kind} needs a line under the current show line ({target_line}); premise "
                              f"{ref[1]} is not written on one. Write it out on a line (pr{ref[1]}) or "
                              f"repeat it in (pr{ref[1]} r {kind})")
            elif ref <= target_line:
                raise Bad(f"line {ref} is above the current show line ({target_line}); bring it "
                          f"in with repetition (r) first")
            found.append(f)
        found += [self.fetch(ref, at) for ref in brought]
        if own is not None:
            found.append(own)
        if kind == "dd":
            if len(found) != 1:
                raise Bad("dd needs one line: the line that matches the show line")
            if found[0] != goal:
                raise Bad(f"dd needs a line that is exactly {show(goal)}")
        elif kind == "cd":
            if not _is(goal, IMP):
                raise Bad("cd can only close a show line that is a conditional")
            if len(found) != 1:
                raise Bad("cd needs one line: the consequent of the show line")
            if found[0] != goal.right:
                raise Bad(f"cd needs the consequent of the show line, {show(goal.right)}")
        elif kind == "ud":
            self.check_ud(goal, found, target_line, at)
        else:
            if len(found) == 1 and own is not None:
                # "5 pr3 mp id" (typed sample, video 6OoV1YyMP-Y at 1:00): this line contradicts one
                # already under the current show, or a premise
                pool = [self.formulas[n] for n in range(target_line + 1, at) if self.available(n, at)]
                pool += list(self.premises)
                partner = [g for g in pool if g == Not(own) or own == Not(g)]
                if not partner:
                    raise Bad("id needs a sentence and its negation; no line under this show "
                              "contradicts this one, so cite the other line")
                found.append(partner[0])
            if len(found) != 2:
                raise Bad("id needs two lines: a sentence and its negation")
            a, b = found
            if a != Not(b) and b != Not(a):
                raise Bad("id needs a sentence and its negation; these two lines are not that")
        self.shows.pop()
        self.report.cancelled.add(target_line)
        self.report.boxed.update(range(target_line + 1, at + 1))
        res.closes = target_line

    def check_ud(self, goal: Formula, found: list, target_line: int, at: int) -> None:
        """ud (rules_spec §6, slide F xKN3MNZhlqY): the show line is ∀αφ and the completing line, under
        it, is φ with the same variable α. Restriction, in its safe reading: α is not free in any line
        that is available at the show line (any line above it, not boxed and not an uncancelled show)
        nor in any premise (the slide says "a premise used in an available line"; every premise is
        taken)."""
        if not (isinstance(goal, Quant) and goal.q == ALL):
            raise Bad("ud can only close a show line whose main operator is ∀ (Show ∀αφ)")
        if len(found) != 1:
            raise Bad("ud needs one line: the show line's sentence without its first ∀, with the same "
                      "variable")
        var = goal.var
        if found[0] != goal.sub:
            raise Bad(f"ud needs a line that is exactly {show(goal.sub)}: the show line without ∀{var}, "
                      f"keeping the same variable {var}")
        for i, p in enumerate(self.premises, 1):
            if var in free_variables(p):
                raise Bad(f"ud restriction: {var} cannot appear unbound in a premise, but it is free in "
                          f"premise {i}")
        for n in range(1, target_line):
            if self.available(n, at) and var in free_variables(self.formulas[n]):
                raise Bad(f"ud restriction: {var} cannot appear unbound in any previous available line, "
                          f"but it is free in line {n} ({show(self.formulas[n])}), which is available "
                          f"at show line {target_line}")

    def close_after(self, kind, plain, brought, own, at, res) -> None:
        try:
            self.close(kind, plain, brought, own, at, res)
        except Bad as err:
            raise Bad(f"the line follows, but the closing does not work: {err}") from None
        self.done = not self.shows

    # ------------------------------------------------------------------------ the lines
    def show_line(self, number: int, ftext: str, jtext: str, res: LineResult) -> None:
        res.kind = "show"
        if jtext:
            raise Bad("a show line has no justification")
        f = parse(ftext[4:])
        if not self.predicate and not is_sentential(f):
            raise Bad("only sentence letters and connectives are checked so far")
        res.formula = f
        if number == 1 and f != self.conclusion:
            raise Bad(f"the first line must be Show {show(self.conclusion)}, the conclusion")
        if number > 1 and not self.shows:
            raise Bad("the derivation must begin with a show line for the conclusion")
        self.formulas[number] = f
        self.is_show.add(number)
        self.shows.append(number)

    def blank_close(self, number: int, p: Parsed, res: LineResult) -> None:
        if p.closing is None or p.bare_pr or p.assumption:
            raise Bad("a line with no formula can only close a show line (dd, cd or id)"
                      if not self.predicate else
                      "a line with no formula can only close a show line (dd, cd, id or ud)")
        if self.predicate and p.closing in ("dd", "cd", "ud") and self.shows and any(
                it[0] == "rule" and it[1] in QARITY for it in p.seq):
            # Logic 2010's "8 eg dd" on a row whose sentence it blanks (F OROAXl9ND00): the row
            # stands for the sentence the closing needs, so it is checked as that sentence written out
            goal = self.formulas[self.shows[-1]]
            if p.closing == "dd":
                implied = goal
            elif p.closing == "cd":
                if not _is(goal, IMP):
                    raise Bad("cd can only close a show line that is a conditional")
                implied = goal.right
            else:
                if not (isinstance(goal, Quant) and goal.q == ALL):
                    raise Bad("ud can only close a show line whose main operator is ∀ (Show ∀αφ)")
                implied = goal.sub
            self.formula_line(number, implied, p, res)
            return
        plain: list = []
        brought: list = []
        refs: list = []
        for it in p.seq:                 # 13 r 9 r id: lines repeated in, then closed
            if it[0] == "cite":
                refs.append(it[1])
                continue
            if it[1] != "r" or it[2] or not refs:
                raise Bad("on a line with no formula, only repetition (r) may come before the closing")
            # "17 12 r id" (T63, video BlngZYYyD08): line 12 is repeated, 17 is cited as it is
            plain += refs[:-1]
            brought.append(refs[-1])
            refs = []
        plain += refs + list(p.closing_refs)
        self.close(p.closing, plain, brought, None, number, res)
        self.done = not self.shows

    def assumption(self, number: int, f: Formula, kind: str) -> None:
        if kind == "ass id" and not self.opt.allow_ass_id:
            raise Bad("this problem does not allow ass id (an assumption for indirect derivation)")
        if kind == "ass cd" and not self.opt.allow_ass_cd:
            raise Bad("this problem does not allow ass cd (an assumption for conditional derivation)")
        if not self.shows:
            raise Bad("there is no show line to make an assumption for")
        cur = self.shows[-1]
        goal = self.formulas[cur]
        if cur in self.assumed:
            raise Bad(f"show line {cur} already has its assumption")
        if self.opt.assumption_right_after_show and number != cur + 1:
            raise Bad("an assumption comes on the line right after its show line")
        if kind == "ass cd":
            if not _is(goal, IMP):
                raise Bad("ass cd is only for a show line that is a conditional")
            if f != goal.left:
                raise Bad(f"for cd, assume the antecedent of the show line: {show(goal.left)}")
        else:
            options_ = {Not(goal)} | ({goal.sub} if isinstance(goal, Not) else set())
            if f not in options_:
                raise Bad("for id, assume the negation of the show line: "
                          + " or ".join(show(x) for x in sorted(options_, key=show)))
        self.assumed.add(cur)
        self.formulas[number] = f

    def chain(self, seq: list, f: Formula, at: int) -> tuple[str, ...]:
        rules = [it[1] for it in seq if it[0] == "rule"]
        if len(rules) > 1 and not self.opt.combined:
            raise Bad("use one rule per line here")
        for rule in rules:
            if rule in DERIVED and self.opt.rules == "basic":
                raise Bad(f"{rule} is a derived rule; this problem allows the ten basic rules only")
            if rule in QDERIVED and self.opt.rules == "basic":
                raise Bad(f"{rule} is a derived rule; this problem allows the basic rules only (the ten "
                          f"sentential rules, ui, eg, ei and ud)")
        if "ei" in rules:
            raise Bad(EI_ALONE)
        resolved = [("cite", self.fetch(it[1], at)) if it[0] == "cite" else it for it in seq]
        return chain_notes(resolved, f, self.opt.qn_textbook)

    def used_letters(self, number: int) -> dict:
        """Every variable letter that appears (free or bound) on an earlier line, in a premise or in
        the conclusion, with where it first appears: ei must instantiate to a letter not among them."""
        where: dict = {}
        for k, res in enumerate(self.report.lines[:number - 1]):
            f = res.formula
            if f is None and k < len(self.raw):
                # a rejected row still counts: its sentence is read as typed, whatever its justification
                text = re.sub(r"^\s*show\b", "", self.raw[k][0], flags=re.I).strip().rstrip(".").rstrip()
                try:
                    f = parse(text) if text else None
                except ParseError:
                    f = None
            if f is not None:
                for v in sorted(qr.all_variables(f)):
                    where.setdefault(v, f"on line {res.number}")
        for i, p in enumerate(self.premises, 1):
            for v in sorted(qr.all_variables(p)):
                where.setdefault(v, f"in premise {i}")
        for v in sorted(qr.all_variables(self.conclusion)):
            where.setdefault(v, "in the conclusion")
        return where

    def ei_line(self, number: int, f: Formula, p: Parsed) -> None:
        rules = [it for it in p.seq if it[0] == "rule"]
        cites = [it for it in p.seq if it[0] == "cite"]
        if (len(rules) != 1 or p.closing is not None or p.brought or len(p.seq) != 2
                or p.seq[0][0] != "cite"):
            raise Bad(EI_ALONE)
        src = self.fetch(cites[0][1], number)
        side = rules[0][2]
        reason = qr.ei_check(src, f, self.used_letters(number), side[1] if side else None)
        if reason:
            raise Bad(reason)

    def formula_line(self, number: int, f: Formula, p: Parsed, res: LineResult) -> None:
        if p.assumption:
            self.assumption(number, f, p.assumption)
            return
        if not self.shows:
            raise Bad("this line is not under any show line")
        if p.bare_pr or p.written is not None or not p.seq:
            # a premise written out: "pr3", the textbook's "pr", or "pr1 8 id" (as the lecturer writes it)
            refs = list(p.closing_refs)
            if p.bare_pr:
                if f not in self.premises:
                    raise Bad("this sentence is not one of the premises, so “pr” does not justify it")
            elif p.written is not None:
                g = self.fetch(p.written, number)
                if g != f:
                    raise Bad(f"premise {p.written[1]} is {show(g)}, not this sentence")
            else:
                cited = [r for r in refs if isinstance(r, tuple)]
                stated = [r for r in cited if self.fetch(r, number) == f]
                if not stated and cited:
                    raise Bad(f"premise {cited[0][1]} is {show(self.fetch(cited[0], number))}, not this "
                              f"sentence, and the line has no rule")
                if not stated:
                    raise Bad("a line with a formula needs a rule before the closing")
                refs.remove(stated[0])
            self.formulas[number] = f
            if p.closing is not None:
                self.close_after(p.closing, refs, p.brought, f, number, res)
            return
        if any(it[0] == "rule" and it[1] == "ei" for it in p.seq):
            self.ei_line(number, f, p)
            self.formulas[number] = f
            return
        brought: list = []
        try:
            notes = self.chain(p.seq, f, number)
        except Bad as first:
            # "11 14 cb 8 r id" (board of video 93iVmELn4yY): the trailing "8 r" repeats line 8
            # in for the closing; it is not a step towards this line's sentence
            rest = list(p.seq)
            while (p.closing is not None and len(rest) >= 3 and rest[-1] == ("rule", "r", "")
                   and rest[-2][0] == "cite"
                   and (rest[-3][0] == "rule" or all(it[0] == "cite" for it in rest[:-1]))):
                brought.insert(0, rest[-2][1])
                rest = rest[:-2]
            if not brought:
                raise
            if any(it[0] == "rule" for it in rest):
                notes = self.chain(rest, f, number)
            elif len(rest) == 1 and isinstance(rest[0][1], tuple) and self.fetch(rest[0][1], number) == f:
                notes = ()                  # "pr1 2 r id": premise 1 written out, line 2 repeated in
            else:
                raise first
        res.note = " ".join(notes)
        self.formulas[number] = f
        if p.closing is not None:
            self.close_after(p.closing, list(p.closing_refs), brought, f, number, res)

    def line(self, number: int, ftext: str, jtext: str, res: LineResult) -> None:
        if not ftext and not jtext:
            res.kind = "blank"
            raise Bad("this line is empty")
        if self.done:
            raise Bad("the derivation is already complete; nothing may follow")
        if re.match(r"show\b", ftext, re.I):
            self.show_line(number, ftext, jtext, res)
            return
        if number == 1:
            raise Bad(f"the first line must be Show {show(self.conclusion)}")
        readings = _tokens(jtext, self.predicate)
        if not ftext:
            res.kind = "close"
        else:
            f = parse(ftext)
            if not self.predicate and not is_sentential(f):
                raise Bad("only sentence letters and connectives are checked so far")
            res.formula = f
        first_error = None
        for tokens in readings:          # "pr 4 id": premise 4 first, then bare pr and line 4
            snap = self.snapshot()
            try:
                p = _parse_tokens(tokens, self.predicate)
                if not ftext:
                    self.blank_close(number, p, res)
                else:
                    self.formula_line(number, f, p, res)
                return
            except Bad as err:
                self.restore(snap)
                res.closes, res.note = None, ""
                first_error = first_error or err
        raise first_error

    def run(self, lines: list[tuple[str, str]]) -> Report:
        report = self.report
        self.raw = [((f or "").strip().rstrip(".").rstrip(), j) for f, j in lines]
        for number, (ftext, jtext) in enumerate(lines, 1):
            res = LineResult(number, depth=len(self.shows))
            report.lines.append(res)
            snap = self.snapshot()
            try:
                ftext = (ftext or "").strip().rstrip(".").rstrip()   # boards end some lines with a full stop
                jtext = (jtext or "").strip()
                self.line(number, ftext, jtext, res)
            except Bad as err:
                self.restore(snap)
                message = str(err)
                if len(message) > MAX_MESSAGE:
                    message = message[:MAX_MESSAGE].rstrip() + " …"
                res.ok, res.message, res.closes, res.note = False, message, None, ""
            except ParseError as err:
                self.restore(snap)
                res.ok, res.message, res.closes, res.note = False, f"not well formed: {err.message}", None, ""
            except Exception as err:                       # noqa: BLE001 - never let a line crash the check
                self.restore(snap)
                res.ok, res.closes, res.note = False, None, ""
                res.message = (f"the checker could not read this line ({type(err).__name__}), so it is "
                               f"not accepted; please write it another way")
        if not report.lines:
            report.message = "Nothing has been entered yet."
        elif not report.ok:
            bad = [str(r.number) for r in report.lines if not r.ok]
            report.message = "There is a problem on line " + ", ".join(bad) + "." if len(bad) == 1 else \
                "There are problems on lines " + ", ".join(bad) + "."
        elif self.shows:
            report.message = ("Every line so far is correct. Still open: show line "
                              + ", ".join(str(s) for s in self.shows) + ".")
        else:
            report.complete = True
            report.message = "The derivation is complete and correct."
        return report


def check(premises: list[Formula], conclusion: Formula, lines: list[tuple[str, str]],
          options: Options | None = None) -> Report:
    """Check a derivation. `lines` holds (formula text, justification text) for each numbered line;
    a show line has formula text starting with 'Show' and no justification. Never raises: a line the
    checker cannot handle is a rejected line."""
    checker = _Checker(premises, conclusion, options or Options())
    try:
        return checker.run(lines)
    except Exception:                                      # noqa: BLE001 - last resort
        report = Report(lines=checker.report.lines)
        report.message = "The checker could not check this derivation."
        if not any(not r.ok for r in report.lines):
            report.lines.append(LineResult(len(report.lines) + 1, ok=False,
                                           message="the checker could not check this derivation"))
        return report
