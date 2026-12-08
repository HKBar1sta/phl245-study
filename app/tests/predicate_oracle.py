"""A semantic oracle for the predicate soundness tests, independent of the derivation checker: it uses
only the finite-model search of phl245.logic.models (find_difference).

countermodel(premises, conclusion) looks for a model of size 1 to 3 in which every premise is true and
the conclusion false. Free variables are read as the course's "every assignment": each free variable is
replaced, consistently across all the formulas, by a name letter not otherwise used, and the model search
ranges over every member such a name may pick out. A model found is a proof of invalidity (it is
re-checked with evaluate() by find_difference); none found proves nothing.
"""

from phl245.logic.models import SignatureError, find_difference, signature
from phl245.logic.quantifier import substitute
from phl245.logic.syntax import AND, OR, Bin, Name, Not, free_variables



class Unjudgeable(Exception):
    """Too many free variables for the spare name letters, or a letter used in two ways."""


def ground(formulas):
    try:
        sig = signature(list(formulas))
    except SignatureError as err:
        raise Unjudgeable(str(err)) from None
    used = set(sig.names) | {o for o, _k in sig.ops}
    free = sorted({v for f in formulas for v in free_variables(f)})
    spare = [c for c in "abcdefgh" if c not in used]
    if len(spare) < len(free):
        raise Unjudgeable("not enough name letters for the free variables")
    out = []
    for f in formulas:
        for v, c in zip(free, spare):
            f = substitute(f, v, Name(c))
        out.append(f)
    return out


def countermodel(premises, conclusion, max_size=3, budget=None):
    """A model (models.Difference) where all premises are true and the conclusion false, or None."""
    *ps, c = ground(list(premises) + [conclusion])
    if ps:
        a = ps[0]
        for p in ps[1:]:
            a = Bin(AND, a, p)
    else:
        a = Bin(OR, c, Not(c))                     # always true: it differs from a ∧ c where c is false
    kwargs = {} if budget is None else {"budget": budget}
    try:
        diff, _coverage = find_difference(a, Bin(AND, a, c), max_size, **kwargs)
    except SignatureError as err:
        raise Unjudgeable(str(err)) from None
    return diff
