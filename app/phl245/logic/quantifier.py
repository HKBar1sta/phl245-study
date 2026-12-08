"""The quantifier rules of Units 6 and 8: ui, eg, ei, qn and av (research/rules_spec.md §6, §6a).

Pure functions on formulas; derivation.py uses them, and the closing ud is checked there. Every check
returns "" when the step is correct and otherwise the reason it is not, in words for the student. Each
rule applies to a whole line only: its quantifier (or the negation of one, for qn) must be the line's
main operator (L [2uF6WwyuT9g 12:23]; slide "A Quantifier or a Negation of Quantifier must be the main
operator", F L0YtcJTSngk S12).

The restrictions follow the lecturer's slides where they are stricter than the textbook (both are
sound; the stricter one is taken so that nothing the slides forbid is accepted):
  ui  from ∀αφ, φ with one term β put for every free α. Slide (F 2uF6WwyuT9g S2): "β cannot be a
      bound variable within φα": no variable of the term may be bound anywhere in φ.
  eg  from φβ, ∃αψ where φβ is ψ with one term β put for every free α (so some, all or none of the
      occurrences of β are generalized). Slide (F 2uF6WwyuT9g S11): restriction 1 "α cannot be a
      bound variable within φβ"; restriction 2 "if α is different from β, then α cannot be free within
      φβ"; and β must be free for α in ψ (no variable of β captured).
  ei  from ∃αφ, φ with one VARIABLE β put for every free α, β new: it appears nowhere (free or bound)
      in any earlier line, premise or the conclusion (slide F xKN3MNZhlqY: "α cannot appear in any
      previous line or premise"). The caller gives the letters already used.
  qn  the four literal forms of the slide (F L0YtcJTSngk S12): ∼∀αφ / ∃α∼φ, ∀α∼φ / ∼∃αφ,
      ∼∃αφ / ∀α∼φ, ∃α∼φ / ∼∀αφ. The textbook's four extra forms with the double negation lumped in
      are refused ("that's cheating", L [L0YtcJTSngk 18:56]) unless the option allows them.
  av  from ∀αφ (or ∃αφ), ∀βφβ (or ∃βφβ) with β put for every free α; "β cannot appear free or bound
      within φ" (slide F xKN3MNZhlqY).
"""

from __future__ import annotations

from .syntax import (ALL, SOME, VARIABLE_LETTERS, Atom, Bin, Eq, Formula, Name, Not, Op, Pred, Quant,
                     Var, free_variables, show)

QN_FORMS = "∼∀αφ to ∃α∼φ, ∃α∼φ to ∼∀αφ, ∼∃αφ to ∀α∼φ, or ∀α∼φ to ∼∃αφ"


# ------------------------------------------------------------------------ terms and variables

def term_variables(t) -> set:
    if isinstance(t, Var):
        return {t.name}
    if isinstance(t, Op):
        out: set = set()
        for s in t.args:
            out |= term_variables(s)
        return out
    return set()


def _subterms(t):
    yield t
    if isinstance(t, Op):
        for s in t.args:
            yield from _subterms(s)


def _atom_terms(f) -> tuple:
    if isinstance(f, Pred):
        return f.args
    if isinstance(f, Eq):
        return (f.left, f.right)
    return ()


def _walk(f):
    """Every subformula occurrence (no recursion limit worries: formulas are at most 200 symbols)."""
    stack = [f]
    while stack:
        g = stack.pop()
        yield g
        if isinstance(g, (Not, Quant)):
            stack.append(g.sub)
        elif isinstance(g, Bin):
            stack.append(g.right)
            stack.append(g.left)


def formula_terms(f: Formula) -> set:
    """Every term that occurs in f, with all its subterms (bound variables included)."""
    out: set = set()
    for g in _walk(f):
        for t in _atom_terms(g):
            out.update(_subterms(t))
    return out


def bound_variables(f: Formula) -> set:
    """The letters of the quantifiers in f."""
    return {g.var for g in _walk(f) if isinstance(g, Quant)}


def all_variables(f: Formula) -> set:
    """Every variable letter that appears in f, free or bound (a quantifier's letter included)."""
    out = bound_variables(f)
    for t in formula_terms(f):
        if isinstance(t, Var):
            out.add(t.name)
    return out


def _sub_term(s, var: str, t):
    if isinstance(s, Var):
        return t if s.name == var else s
    if isinstance(s, Op):
        return Op(s.name, tuple(_sub_term(a, var, t) for a in s.args))
    return s


def substitute(f: Formula, var: str, t) -> Formula:
    """f with the term t put for every free occurrence of the variable var (no capture check)."""
    if isinstance(f, Atom):
        return f
    if isinstance(f, Pred):
        return Pred(f.name, tuple(_sub_term(a, var, t) for a in f.args))
    if isinstance(f, Eq):
        return Eq(_sub_term(f.left, var, t), _sub_term(f.right, var, t))
    if isinstance(f, Not):
        return Not(substitute(f.sub, var, t))
    if isinstance(f, Bin):
        return Bin(f.op, substitute(f.left, var, t), substitute(f.right, var, t))
    if isinstance(f, Quant):
        return f if f.var == var else Quant(f.q, f.var, substitute(f.sub, var, t))
    raise TypeError(f)


def free_for(t, var: str, f: Formula) -> bool:
    """True when no variable of t would be bound by a quantifier of f if t were put for the free
    occurrences of var in f."""
    tv = term_variables(t)
    stack = [(f, frozenset())]
    while stack:
        g, bound = stack.pop()
        if isinstance(g, Quant):
            if g.var != var:
                stack.append((g.sub, bound | {g.var}))
        elif isinstance(g, Not):
            stack.append((g.sub, bound))
        elif isinstance(g, Bin):
            stack.append((g.left, bound))
            stack.append((g.right, bound))
        elif bound & tv and any(var in term_variables(a) for a in _atom_terms(g)):
            return False
    return True


class _NoMatch(Exception):
    pass


_NONE = object()


def _match_term(s, t, var: str, bound: frozenset, found: list) -> None:
    if isinstance(s, Var) and s.name == var and var not in bound:
        if found[0] is _NONE:
            found[0] = t
        elif found[0] != t:
            raise _NoMatch
        return
    if type(s) is not type(t):
        raise _NoMatch
    if isinstance(s, Op):
        if s.name != t.name or len(s.args) != len(t.args):
            raise _NoMatch
        for a, b in zip(s.args, t.args):
            _match_term(a, b, var, bound, found)
    elif s != t:
        raise _NoMatch


def _match(f, g, var: str, bound: frozenset, found: list) -> None:
    if type(f) is not type(g):
        raise _NoMatch
    if isinstance(f, Atom):
        if f != g:
            raise _NoMatch
    elif isinstance(f, (Pred, Eq)):
        if isinstance(f, Pred) and (f.name != g.name or len(f.args) != len(g.args)):
            raise _NoMatch
        for a, b in zip(_atom_terms(f), _atom_terms(g)):
            _match_term(a, b, var, bound, found)
    elif isinstance(f, Not):
        _match(f.sub, g.sub, var, bound, found)
    elif isinstance(f, Bin):
        if f.op != g.op:
            raise _NoMatch
        _match(f.left, g.left, var, bound, found)
        _match(f.right, g.right, var, bound, found)
    elif isinstance(f, Quant):
        if f.q != g.q or f.var != g.var:
            raise _NoMatch
        _match(f.sub, g.sub, var, bound | {f.var}, found)
    else:
        raise _NoMatch


def match_instance(body: Formula, var: str, g: Formula) -> tuple[bool, object]:
    """Is g the result of putting one term for every free occurrence of var in body, with nothing else
    changed? Returns (True, the term) or (True, None) when var is not free in body (then g == body), or
    (False, None)."""
    found = [_NONE]
    try:
        _match(body, g, var, frozenset(), found)
    except _NoMatch:
        return False, None
    return True, (None if found[0] is _NONE else found[0])


def _guess_term(body: Formula, var: str, g: Formula):
    """The term g has where body first has a free var, read where the two have the same shape (for a
    message only: what the student probably meant to put in)."""
    stack = [(body, g, frozenset())]
    while stack:
        f, h, bound = stack.pop()
        if type(f) is not type(h):
            continue
        if isinstance(f, (Pred, Eq)):
            if isinstance(f, Pred) and (f.name != h.name or len(f.args) != len(h.args)):
                continue
            for a, b in zip(_atom_terms(f), _atom_terms(h)):
                if isinstance(a, Var) and a.name == var and var not in bound:
                    return b
        elif isinstance(f, Not):
            stack.append((f.sub, h.sub, bound))
        elif isinstance(f, Bin) and f.op == h.op:
            stack.append((f.right, h.right, bound))
            stack.append((f.left, h.left, bound))
        elif isinstance(f, Quant) and f.q == h.q and f.var == h.var:
            stack.append((f.sub, h.sub, bound | {f.var}))
    return None


def _is_q(f, q: str) -> bool:
    return isinstance(f, Quant) and f.q == q


def _kind(t) -> str:
    if isinstance(t, Name):
        return f"the name {t}"
    if isinstance(t, Op):
        return f"the operation term {t}"
    return f"the variable {t}"


# ------------------------------------------------------------------------------- the rules

def ui_check(src: Formula, target: Formula, term=None) -> str:
    if not _is_q(src, ALL):
        return (f"ui needs a line whose main operator is ∀; the main operator of {show(src)} is not "
                f"(the rules apply to whole lines only)")
    var, body = src.var, src.sub
    if term is None:
        ok, term = match_instance(body, var, target)
        if not ok:
            guess = _guess_term(body, var, target)
            hint = (f" (ui to {guess} gives {show(substitute(body, var, guess))})"
                    if guess is not None else "")
            return (f"{show(target)} is not an instance of {show(src)}: ui drops the ∀{var} and puts one "
                    f"and the same term for every {var} it bound, and changes nothing else{hint}")
        if term is None:
            return ""                                   # ∀ binds nothing: the line is the body as it is
    expected = substitute(body, var, term)
    clash = sorted(term_variables(term) & bound_variables(body))
    if clash:
        return (f"ui may not put {term} for {var}: {', '.join(clash)} is a bound variable within "
                f"{show(body)} (restriction: β cannot be a bound variable within φα)")
    if target != expected:
        return f"ui to {term} gives {show(expected)}, not {show(target)}"
    return ""


def eg_check(src: Formula, target: Formula) -> str:
    if not _is_q(target, SOME):
        return f"eg gives a sentence whose main operator is ∃; {show(target)} is not one"
    var, body = target.var, target.sub
    if var in bound_variables(src):
        return (f"eg may not generalize to {var}: {var} is a bound variable within {show(src)} "
                f"(restriction 1: α cannot be a bound variable within φβ)")
    ok, term = match_instance(body, var, src)
    if not ok:
        note = (f" ({var} is free in {show(src)}; restriction 2: if α is different from β, α cannot be "
                f"free within φβ)" if var in free_variables(src) else "")
        return (f"{show(target)} does not follow by eg from {show(src)}: eg replaces some or all "
                f"occurrences of ONE term by {var}, and changes nothing else{note}")
    if term is None:
        return ""                                       # nothing generalized (L: "the weirdest generalization")
    if term != Var(var) and var in free_variables(src):
        return (f"eg may not generalize to {var}: {var} is free in {show(src)} and differs from the term "
                f"{term} (restriction 2: if α is different from β, α cannot be free within φβ)")
    if not free_for(term, var, body):
        return (f"in {show(target)} the term {term} would be captured by a quantifier: a variable of "
                f"{term} is bound where {var} stands")
    return ""


def ei_check(src: Formula, target: Formula, used: dict, term=None) -> str:
    """used: variable letter -> where it already appears ("on line 3", "in premise 2", ...)."""
    if not _is_q(src, SOME):
        return (f"ei needs a line whose main operator is ∃; the main operator of {show(src)} is not "
                f"(the rules apply to whole lines only)")
    var, body = src.var, src.sub
    ok, found = match_instance(body, var, target)
    if not ok:
        guess = _guess_term(body, var, target)
        hint = (f" (ei to {guess} gives {show(substitute(body, var, guess))})"
                if guess is not None else "")
        return (f"{show(target)} is not an instance of {show(src)}: ei drops the ∃{var} and puts one new "
                f"variable for every {var} it bound, and changes nothing else{hint}")
    if term is not None and not isinstance(term, Var):
        return (f"ei must instantiate to a variable (a letter i to z) that is new to the derivation, "
                f"not to {_kind(term)}")
    if found is None:
        if term is not None and term.name in used:
            return f"{term.name} is not a new variable: it already appears {used[term.name]}"
        if term is None and all(v in used for v in VARIABLE_LETTERS):
            return "ei needs a new variable, and every variable letter i to z is already used"
        return ""                                       # ∃ binds nothing: the line is the body as it is
    if not isinstance(found, Var):
        return (f"ei must instantiate to a variable (a letter i to z) that is new to the derivation, "
                f"not to {_kind(found)}")
    if term is not None and term != found:
        return f"the justification says ei/{term}, but the line puts {found} for {var}"
    if found.name in used:
        return (f"{found.name} is not a new variable: it already appears {used[found.name]}. ei needs a "
                f"variable that appears in no previous line or premise")
    return ""


def qn_results(src: Formula, textbook: bool = False) -> set:
    out: set = set()
    if isinstance(src, Not) and _is_q(src.sub, ALL):                  # ∼∀αφ ⇒ ∃α∼φ
        out.add(Quant(SOME, src.sub.var, Not(src.sub.sub)))
    if isinstance(src, Not) and _is_q(src.sub, SOME):                 # ∼∃αφ ⇒ ∀α∼φ
        out.add(Quant(ALL, src.sub.var, Not(src.sub.sub)))
    if _is_q(src, SOME) and isinstance(src.sub, Not):                 # ∃α∼φ ⇒ ∼∀αφ
        out.add(Not(Quant(ALL, src.var, src.sub.sub)))
    if _is_q(src, ALL) and isinstance(src.sub, Not):                  # ∀α∼φ ⇒ ∼∃αφ
        out.add(Not(Quant(SOME, src.var, src.sub.sub)))
    if textbook:
        out |= qn_lumped(src)
    return out


def qn_lumped(src: Formula) -> set:
    """The textbook's four extra qn cases, with a double negation dropped or added in the same step."""
    out: set = set()
    if isinstance(src, Not) and isinstance(src.sub, Quant) and isinstance(src.sub.sub, Not):
        other = SOME if src.sub.q == ALL else ALL                     # ∼∀α∼φ ⇒ ∃αφ ; ∼∃α∼φ ⇒ ∀αφ
        out.add(Quant(other, src.sub.var, src.sub.sub.sub))
    if isinstance(src, Quant):
        other = SOME if src.q == ALL else ALL                         # ∀αφ ⇒ ∼∃α∼φ ; ∃αφ ⇒ ∼∀α∼φ
        out.add(Not(Quant(other, src.var, Not(src.sub))))
    return out


def qn_check(src: Formula, target: Formula, textbook: bool = False) -> str:
    if target in qn_results(src, textbook):
        return ""
    if target in qn_lumped(src):
        return ("this is qn with the double negation dropped or added in the same step, which the "
                "lectures do not allow (“that's cheating”): use the literal qn form, then dn on a line "
                "of its own (after ui or ei if the negations sit inside the quantifier)")
    return (f"{show(target)} does not follow by qn from {show(src)}: qn turns {QN_FORMS}, with the "
            f"quantifier (or its negation) the main operator of the line")


def av_result(src: Formula, letter: str) -> Formula | None:
    """∀βφβ from ∀αφα (or ∃), when β is allowed: None otherwise."""
    if not isinstance(src, Quant) or letter in all_variables(src.sub):
        return None
    return Quant(src.q, letter, substitute(src.sub, src.var, Var(letter)))


def av_check(src: Formula, target: Formula) -> str:
    if not isinstance(src, Quant):
        return (f"av needs a line whose main operator is a quantifier; {show(src)} is not one "
                f"(the rules apply to whole lines only)")
    if not isinstance(target, Quant) or target.q != src.q:
        return f"av keeps the quantifier {src.q} and changes only its variable"
    if target.var == src.var:
        return f"av changes the variable {src.var} to another variable; here it stays {src.var}"
    if target.var in all_variables(src.sub):
        return (f"av may not change {src.var} to {target.var}: {target.var} appears in {show(src.sub)} "
                f"(restriction: β cannot appear free or bound within φ)")
    if av_result(src, target.var) != target:
        return (f"{show(target)} is not {show(src)} with {target.var} put for {src.var} everywhere "
                f"{src.var} is bound by the first quantifier")
    return ""


def check(rule: str, src: Formula, target: Formula, term=None, textbook_qn: bool = False) -> str:
    """The reason the step src ⇒ target is not a correct use of the rule ("" when it is). Not for ei."""
    if rule == "ui":
        return ui_check(src, target, term)
    if rule == "eg":
        return eg_check(src, target)
    if rule == "qn":
        return qn_check(src, target, textbook_qn)
    if rule == "av":
        return av_check(src, target)
    raise ValueError(rule)


def candidates(rule: str, src: Formula, term, terms: list, letters: list, existentials: list,
               textbook_qn: bool = False) -> list:
    """What the rule may give from src in the middle of a combined line, where the line's sentence
    does not yet say what the result is. The choices are bounded by what occurs on the line: ui puts
    a term that occurs in the line's sentence or a cited sentence (or the /term written), eg builds an
    existential that occurs in one of them, av uses a letter that occurs in one of them. Every result
    returned is a correct use of the rule."""
    out: set = set()
    if rule == "ui":
        if not _is_q(src, ALL):
            return []
        options = [term] if term is not None else terms
        if src.var not in free_variables(src.sub) and term is None:
            out.add(src.sub)
        for t in options:
            g = substitute(src.sub, src.var, t)
            if ui_check(src, g, t) == "":
                out.add(g)
    elif rule == "eg":
        out.update(e for e in existentials if eg_check(src, e) == "")
    elif rule == "qn":
        out = qn_results(src, textbook_qn)
    elif rule == "av":
        for letter in letters:
            g = av_result(src, letter)
            if g is not None and g != src:
                out.add(g)
    return sorted(out, key=show)
