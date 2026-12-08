"""The Unit 9 model tasks, without GTK: problems, checking a student's model, and what the app knows
about whether a model exists.

Task kinds, as the lectures teach them (research/unit9.md R4 and the semantic-property slide of
RD8B0F7Muzc at 15:35-16:30, which crosses out every property that needs all interpretations and leaves
Consistent, Invalid and Contingent):
  'invalid'     give a model in which every premise is true and the conclusion false;
  'consistent'  give a model in which every sentence of the set is true (with one sentence: make it
                true, as on the "Make ∀x(Fx∧∃y(∼By↔Gx)) true" slide of OCbafT5WnJ8, which shows the
                sentence is not a contradiction);
  'expansion'   type the truth-functional expansion of each sentence over a UD of n members (tfe.py).
Not offered: showing a sentence contingent (two models; the lectures show this only with intensional
interpretations, FPVHgLiaWhs 14:53), "not a tautology" and "not equivalent" (no lecture sets them).

What the app says about existence never goes beyond what it established:
  * a model it found (and re-checked with models.evaluate) is reported as found;
  * for MONADIC sentences (one-place predicates, names, sentence letters; no identity) the question is
    decided exactly with models.decide_monadic: an argument is valid iff (P1 ∧ ... ∧ Pn) → C is
    equivalent to a tautology (C → C), a set is inconsistent iff S1 ∧ ... ∧ Sn is equivalent to a
    contradiction (∼(S1 → S1)); a "different" verdict comes with the model;
  * otherwise only a bounded search (models.find_difference) is run, and "none found" is reported with
    its bound and the words "that is not a proof".
"""

from __future__ import annotations

import json
from importlib import resources
from typing import NamedTuple

from .models import (DEFAULT_MAX_SIZE, Model, SignatureError, TooDeepError, WorkBudget, WorkExceeded,
                     decide_monadic,
                     evaluate, find_difference, is_monadic, signature)
from .modeltext import MAX_UD
from .practice import MAX_SENTENCES
from .syntax import ALL, AND, IMP, SOME, Bin, Formula, Not, Quant, free_variables, parse, show
from .tfe import MAX_UD as MAX_EXPANSION_UD
from .tfe import instantiate, typable, with_numerals

KINDS = ("invalid", "consistent", "expansion")
# Most evaluation steps (one per subformula visited) that checking one model may take, the explanations
# with their witnesses included, and most values remembered by each evaluation: about a second and a few
# megabytes at most, whatever the sentences. Past the budget the check says so and grades nothing.
CHECK_WORK = 300_000
CHECK_MEMO = 50_000
SEARCH_SIZE = DEFAULT_MAX_SIZE        # the search tries universes of 1 to 3 members ...
SEARCH_LIMIT = MAX_UD                 # ... or up to the problem's own UD size, at most 4


def load_problems() -> list[dict]:
    text = resources.files("phl245.content").joinpath("models.json").read_text(encoding="utf-8")
    return json.loads(text)["problems"]


# ------------------------------------------------------------------ problems

class Task(NamedTuple):
    kind: str
    premises: tuple          # invalid: the premises; consistent / expansion: the sentences
    conclusion: Formula | None
    ud: int | None           # the UD size stated for the problem (expansion: required)

    @property
    def sentences(self) -> list:
        return list(self.premises) + ([self.conclusion] if self.conclusion is not None else [])

    def labels(self) -> list[str]:
        if self.kind == "invalid":
            return [f"Premise {n}" for n in range(1, len(self.premises) + 1)] + ["Conclusion"]
        if len(self.premises) == 1 and self.kind == "consistent":
            return ["The sentence"]
        return [f"Sentence {n}" for n in range(1, len(self.premises) + 1)]


def task_of(problem: dict) -> Task:
    """The parsed task of a content problem (models.json). ValueError if it cannot be used."""
    kind = problem.get("kind")
    if kind not in KINDS:
        raise ValueError(f"unknown kind {kind!r}")
    if kind == "invalid":
        premises = tuple(parse(t) for t in problem.get("premises", []))
        conclusion = parse(problem["conclusion"])
    else:
        premises, conclusion = tuple(parse(t) for t in problem["sentences"]), None
    task = Task(kind, premises, conclusion, problem.get("ud"))
    problem_text = sentences_problem(task.sentences)
    if problem_text:
        raise ValueError(problem_text)
    if kind == "expansion":
        if not isinstance(task.ud, int) or not 1 <= task.ud <= MAX_EXPANSION_UD:
            raise ValueError(f"an expansion needs a UD of 1 to {MAX_EXPANSION_UD} members")
        for f in task.sentences:
            why = typable(f, task.ud)
            if why:
                raise ValueError(f"{show(f)}: {why}")
    elif task.ud is not None and not (isinstance(task.ud, int) and 1 <= task.ud <= MAX_UD):
        raise ValueError(f"the UD size must be 1 to {MAX_UD}")
    return task


def sentences_problem(formulas: list) -> str | None:
    """Why these sentences cannot be a task here (None if they can): too many, not all closed, a letter
    used with two numbers of terms, or an operation symbol."""
    if not formulas:
        return "there is no sentence"
    if len(formulas) > MAX_SENTENCES:
        return f"that has {len(formulas)} sentences: use at most {MAX_SENTENCES}"
    for f in formulas:
        free = free_variables(f)
        if free:
            return (f"{show(f)} is not a sentence: {', '.join(free)} {'is' if len(free) == 1 else 'are'} "
                    "free (use closed sentences only)")
    try:
        sig = signature(list(formulas))
    except SignatureError as err:
        return f"{err}: each letter must always have the same number of terms"
    if sig.ops:
        return "operation symbols are not used in this tool (no Unit 9 board puts one in a model)"
    return None


def own_task(kind: str, text: str, ud: int | None = None) -> Task:
    """A task from the student's own sentences, typed as for the truth-table tool: 'A, B ∴ C' for an
    argument, 'A, B' for a set, 'A' for one sentence. ParseError or ValueError with the reason."""
    from .practice import parse_problem
    shape, formulas, conclusion = parse_problem(text)
    if kind == "invalid":
        if shape != "argument":
            raise ValueError("an argument needs ∴ (or /, or the word therefore) before its conclusion")
        task = Task("invalid", tuple(formulas), conclusion, None)
    else:
        if shape == "argument":
            raise ValueError("take out the ∴: this task is about a set of sentences, not an argument")
        task = Task(kind, tuple(formulas), None, ud if kind == "expansion" else None)
    why = sentences_problem(task.sentences)
    if why:
        raise ValueError(why)
    if kind == "expansion":
        if not isinstance(ud, int) or not 1 <= ud <= MAX_EXPANSION_UD:
            raise ValueError(f"choose a UD of 1 to {MAX_EXPANSION_UD} members")
        for f in task.sentences:
            reason = typable(f, ud)
            if reason:
                raise ValueError(f"{show(f)}: {reason}")
    return task


# ------------------------------------------------------------------ feedback

def _tf(v: bool) -> str:
    return "true" if v else "false"


def _strip_not(f: Formula) -> Formula:
    while isinstance(f, Not):
        f = f.sub
    return f


def _value(f: Formula, model: Model, budget: WorkBudget) -> bool:
    return evaluate(f, model, work=budget, memo_limit=CHECK_MEMO)


def quantifier_note(q: Quant, model: Model, budget: WorkBudget | None = None) -> str:
    """For a universal that is false or an existential that is true, the first member that shows it
    (the witness), with the instance in expansion notation; otherwise what holds of every member.
    Evaluation takes its steps from budget (a fresh CHECK_WORK if none): WorkExceeded past it."""
    budget = budget if budget is not None else WorkBudget(CHECK_WORK)
    named = with_numerals(model)
    value = _value(q, model, budget)
    for d in range(model.size):
        inst = instantiate(q.sub, q.var, d)
        v = _value(inst, named, budget)
        if q.q == ALL and not v:
            return f"{show(q)} is false: it fails for {q.var} = {d}, since {show(inst)} is false."
        if q.q == SOME and v:
            return f"{show(q)} is true: {q.var} = {d} is a witness, since {show(inst)} is true."
    if q.q == ALL:
        return f"{show(q)} is true: it holds for every member of the UD."
    assert not value
    return f"{show(q)} is false: no member of the UD makes it true."


class SentenceResult(NamedTuple):
    label: str
    formula: Formula
    value: bool
    wanted: bool | None      # the value the task needs (None for an expansion task)
    detail: str              # why: the witness, or the values of the two sides

    @property
    def as_needed(self) -> bool:
        return self.wanted is None or self.value == self.wanted

    def text(self) -> str:
        head = f"{self.label} is {_tf(self.value)}"
        if self.wanted is not None:
            head += " ✓ as needed" if self.as_needed else f" ✗ (it must be {_tf(self.wanted)})"
        return head + (f". {self.detail}" if self.detail else ".")


def explain(f: Formula, model: Model, budget: WorkBudget | None = None) -> str:
    """Why f has its value in the model: for a quantified sentence (after any ∼) the witness or
    counterexample member; for a binary sentence the values of its two sides, with a witness for a side
    that is quantified. Evaluation takes its steps from budget (a fresh CHECK_WORK if none)."""
    budget = budget if budget is not None else WorkBudget(CHECK_WORK)
    core = _strip_not(f)
    if isinstance(core, Quant):
        return quantifier_note(core, model, budget)
    if isinstance(core, Bin):
        notes = []
        for side, part in (("left", core.left), ("right", core.right)):
            inner = _strip_not(part)
            if inner is part and isinstance(part, Quant):
                notes.append(f"its {side} side: " + quantifier_note(part, model, budget))
            else:
                text = f"its {side} side {show(part)} is {_tf(_value(part, model, budget))}"
                if isinstance(inner, Quant):
                    text += f" ({quantifier_note(inner, model, budget)[:-1]})"
                notes.append(text)
        out = "; ".join(notes) + "."
        return out[0].upper() + out[1:]
    return ""


class CheckTooLarge(WorkExceeded):
    """Checking a model (with its explanations) would take more than CHECK_WORK steps. The message says
    so to the student; nothing has been graded."""


CHECK_TOO_LARGE = ("The app could not finish checking this model: evaluating these sentences in it takes "
                   "more work than the app allows for one check, so it cannot say whether the model does "
                   "the job. Nothing was graded or recorded. Try shorter sentences or a smaller universe.")


class CheckResult(NamedTuple):
    ok: bool
    lines: list              # SentenceResult per sentence
    verdict: str             # one sentence for the top of the feedback


def check_model(task: Task, model: Model) -> CheckResult:
    """Evaluate every sentence of the task in the model and say whether it does what the task asks.
    The values and their explanations share one budget of CHECK_WORK steps (each evaluation remembers at
    most CHECK_MEMO values); CheckTooLarge, with the message for the student, when it runs out."""
    if task.kind == "expansion":
        raise ValueError("an expansion task is not checked with a model")
    sentences = task.sentences
    wanted = [True] * len(task.premises) + ([False] if task.kind == "invalid" else [])
    budget = WorkBudget(CHECK_WORK)
    try:
        lines = [SentenceResult(label, f, _value(f, model, budget), want, explain(f, model, budget))
                 for label, f, want in zip(task.labels(), sentences, wanted)]
    except WorkExceeded:
        raise CheckTooLarge(CHECK_TOO_LARGE) from None
    ok = all(r.as_needed for r in lines)
    if task.kind == "invalid":
        verdict = ("Correct: every premise is true and the conclusion is false, so this model shows the "
                   "argument is invalid." if ok else
                   "Not yet: this model does not make every premise true and the conclusion false.")
    elif len(sentences) == 1:
        verdict = ("Correct: the sentence is true in this model, so it is not a contradiction." if ok else
                   "Not yet: the sentence is false in this model.")
    else:
        verdict = ("Correct: every sentence is true in this model, so the set is consistent." if ok else
                   "Not yet: not every sentence is true in this model.")
    return CheckResult(ok, lines, verdict)


# ------------------------------------------------------------------ does a model exist?

class Existence(NamedTuple):
    status: str              # 'found', 'none' (proved) or 'unknown'
    model: Model | None      # the model found ('found' only), re-checked with evaluate()
    message: str             # what the app may say, in full


def _conj(formulas: list) -> Formula:
    out = formulas[0]
    for f in formulas[1:]:
        out = Bin(AND, out, f)
    return out


def targets(task: Task) -> tuple[Formula, Formula, bool]:
    """(target, contrast, wanted value of target): a model doing what the task asks is exactly a model
    where target has the wanted value; contrast has the other value in every model, so a model where the
    two differ is such a model."""
    if task.kind == "invalid":
        target = Bin(IMP, _conj(list(task.premises)), task.conclusion) if task.premises else task.conclusion
        return target, Bin(IMP, task.conclusion, task.conclusion), False
    first = task.premises[0]
    return _conj(list(task.premises)), Not(Bin(IMP, first, first)), True


def search_size(task: Task) -> int:
    return min(SEARCH_LIMIT, max(SEARCH_SIZE, task.ud or 0))


def find_model(task: Task) -> Existence:
    """Find a model doing what the task asks, or establish that there is none, or say how far the
    search went. Deterministic."""
    if task.kind == "expansion":
        raise ValueError("an expansion task has no model to find")
    target, contrast, want = targets(task)
    invalid = task.kind == "invalid"
    thing = "countermodel (a model with every premise true and the conclusion false)" if invalid else (
        "model making the sentence true" if len(task.premises) == 1 else "model making every sentence true")
    try:
        return _find_model(task, target, contrast, want, invalid, thing)
    except TooDeepError:
        # the sentences are within the parser's limit, but the search joins them into one that is nested
        # too deeply for it (review gate 3j, finding 3): nothing is known either way
        return Existence("unknown", None, (
            f"The app could not finish looking for a {thing}: these sentences are nested too deeply "
            "for its search. That says nothing about whether there is one."))


def _find_model(task: Task, target: Formula, contrast: Formula, want: bool, invalid: bool,
                thing: str) -> Existence:
    if all(is_monadic(f) for f in task.sentences):
        decision = decide_monadic(target, contrast)
        if decision.verdict == "different":
            model = decision.info.model
            assert evaluate(target, model) == want
            return Existence("found", model, f"The app found a {thing}.")
        if decision.verdict == "equivalent":
            if invalid:
                return Existence("none", None, "This argument is valid: no model can make every premise "
                                               "true and the conclusion false. (Its predicates are all "
                                               "one-place, so the app decided this exactly.)")
            if len(task.premises) == 1:
                return Existence("none", None, "This sentence is false in every model (a contradiction), "
                                               "so no model can make it true. (Its predicates are all "
                                               "one-place, so the app decided this exactly.)")
            return Existence("none", None, "This set is inconsistent: no model makes every sentence true. "
                                           "(Its predicates are all one-place, so the app decided this "
                                           "exactly.)")
    found, coverage = find_difference(target, contrast, max_size=search_size(task))
    if found is not None:
        assert evaluate(target, found.model) == want
        return Existence("found", found.model, f"The app found a {thing}.")
    return Existence("unknown", None, (
        f"The app found no {thing} among {coverage.describe()}. That is not a proof that there is "
        "none: one may need a bigger universe, or be a model the search did not try. The app cannot "
        "decide this in general for many-place predicates or identity."))


def existence_hint(known: Existence) -> str:
    """What the Check feedback says about existence after a model that does not do the job: keep trying
    when the app has a model the page can read; when its model is larger than the page reads (MAX_UD),
    that it cannot be typed here, without claiming that no smaller model exists (not established);
    otherwise what the search established (known.message)."""
    if known.status != "found":
        return known.message
    if known.model.size > MAX_UD:
        return (f"The app found such a model, but it has {known.model.size} members and this page reads "
                f"models of at most {MAX_UD}, so that one cannot be typed here (Show one model shows it). "
                f"Whether a model with at most {MAX_UD} members exists, the app has not established.")
    return "There is such a model: keep trying, or ask for one with Show one model."


# ------------------------------------------------------------------ helpers for the page

def title(problem_or_task) -> str:
    """One line naming the problem: the argument with ∴, or the sentences separated by commas."""
    task = problem_or_task if isinstance(problem_or_task, Task) else task_of(problem_or_task)
    if task.kind == "invalid":
        left = ",  ".join(show(f) for f in task.premises)
        return (left + "   ∴   " if left else "∴   ") + show(task.conclusion)
    return ",   ".join(show(f) for f in task.premises)


def describe_kind(task: Task) -> str:
    if task.kind == "invalid":
        return "Show the argument is invalid: give a model in which every premise is true and the " \
               "conclusion is false."
    if task.kind == "consistent":
        if len(task.premises) == 1:
            return "Make the sentence true: give a model in which it is true (this shows it is not a " \
                   "contradiction)."
        return "Show the set is consistent: give a model in which every sentence is true."
    members = ", ".join(str(d) for d in range(task.ud))
    return (f"Truth-functional expansion: expand each sentence over UD: {{{members}}}. A universal becomes "
            "a conjunction and an existential a disjunction, one part per member, with the members' "
            "numerals as names (F0, G(01)).")
