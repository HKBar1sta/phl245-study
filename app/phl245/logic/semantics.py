"""Truth tables and the semantic properties of sentential logic (Unit 2).

Row order is the lecturer's "splitting" order: the first letter is true in the top half of the table
and false in the bottom half, the next letter splits each half, and so on, so TVA 1 makes every
letter true (research/unit2.md, section 4).
"""

from __future__ import annotations

from itertools import product

from .syntax import (AND, IFF, IMP, OR, Atom, Bin, Formula, Not, connective_occurrences, is_sentential,
                     subformulas)

TVA = dict  # letter -> bool


def letters_of(formulas) -> list[str]:
    """Sentence letters of one formula or several, alphabetical."""
    if not isinstance(formulas, (list, tuple)):
        formulas = [formulas]
    found = set()
    for f in formulas:
        if not is_sentential(f):
            raise ValueError("truth tables apply to sentential formulas only")
        found.update(g.name for g in subformulas(f) if isinstance(g, Atom))
    return sorted(found)


def evaluate(f: Formula, tva: TVA) -> bool:
    negated = False
    while isinstance(f, Not):            # a run of negations is a loop, not a deep recursion
        f, negated = f.sub, not negated
    return _evaluate_core(f, tva) != negated


def _evaluate_core(f: Formula, tva: TVA) -> bool:
    if isinstance(f, Atom):
        return tva[f.name]
    if isinstance(f, Bin):
        a, b = evaluate(f.left, tva), evaluate(f.right, tva)
        if f.op == AND:
            return a and b
        if f.op == OR:
            return a or b
        if f.op == IMP:
            return (not a) or b
        if f.op == IFF:
            return a == b
    raise ValueError("truth tables apply to sentential formulas only")


def assignments(letters: list[str]) -> list[TVA]:
    """Every truth-value assignment, in the splitting order (all true first)."""
    return [dict(zip(letters, values)) for values in product((True, False), repeat=len(letters))]


def column(f: Formula, letters: list[str]) -> list[bool]:
    """The truth value of f on each TVA: the column under its main connective."""
    return [evaluate(f, tva) for tva in assignments(letters)]


def table(formulas: list[Formula]) -> dict:
    """A full truth table for several formulas over their shared letters.

    Returns {'letters', 'rows': [TVA...], 'columns': [[bool...] per formula],
             'steps': [[(subformula, [bool...])...] per formula]}.
    'steps' lists the column under every connective occurrence, innermost first and left to right, as
    one writes the table (a repeated subformula gets a column at each place it stands).
    """
    letters = letters_of(formulas)
    rows = assignments(letters)
    columns = [[evaluate(f, tva) for tva in rows] for f in formulas]
    steps = []
    for f in formulas:
        steps.append([(g, [evaluate(g, tva) for tva in rows])
                      for g in connective_occurrences(f)])
    return {"letters": letters, "rows": rows, "columns": columns, "steps": steps}


# ---------------------------------------------------------------- single sentences

def classify_sentence(f: Formula) -> str:
    """'tautology', 'contradiction' or 'contingent'."""
    col = column(f, letters_of(f))
    if all(col):
        return "tautology"
    if not any(col):
        return "contradiction"
    return "contingent"


# ------------------------------------------------------------------ sets of sentences

def consistent_rows(formulas: list[Formula]) -> list[int]:
    """1-based numbers of the TVAs on which every sentence is true."""
    letters = letters_of(formulas)
    return [i + 1 for i, tva in enumerate(assignments(letters))
            if all(evaluate(f, tva) for f in formulas)]


def is_consistent(formulas: list[Formula]) -> bool:
    return bool(consistent_rows(formulas))


def are_equivalent(formulas: list[Formula]) -> bool:
    """Logically equivalent: on every TVA the sentences all have the same truth value."""
    letters = letters_of(formulas)
    for tva in assignments(letters):
        values = {evaluate(f, tva) for f in formulas}
        if len(values) > 1:
            return False
    return True


def equivalent(a: Formula, b: Formula) -> bool:
    return are_equivalent([a, b])


# ------------------------------------------------------------------------ arguments

def counterexample_rows(premises: list[Formula], conclusion: Formula) -> list[int]:
    """1-based numbers of the TVAs with every premise true and the conclusion false."""
    letters = letters_of(list(premises) + [conclusion])
    return [i + 1 for i, tva in enumerate(assignments(letters))
            if all(evaluate(p, tva) for p in premises) and not evaluate(conclusion, tva)]


def is_valid(premises: list[Formula], conclusion: Formula) -> bool:
    return not counterexample_rows(premises, conclusion)


def tva_shows_invalid(premises: list[Formula], conclusion: Formula, tva: TVA) -> bool:
    """Does this TVA make every premise true and the conclusion false?"""
    return all(evaluate(p, tva) for p in premises) and not evaluate(conclusion, tva)


def tva_shows_consistent(formulas: list[Formula], tva: TVA) -> bool:
    return all(evaluate(f, tva) for f in formulas)


def format_tva(tva: TVA) -> str:
    return ", ".join(f"{k}: {'T' if v else 'F'}" for k, v in sorted(tva.items()))
