"""Randomized soundness test for the quantifier rules (Units 6 and 8).

Derivations come from three seeded sources:
  * mutations of the board derivations in tests/fixtures/board_derivations_predicate.json (a letter, a
    variable or term, a quantifier, a cited line number, a rule name or a /term changed; a line dropped
    or repeated; a premise or the conclusion changed, with its show line);
  * derivations built forward here by applying ui, ei, eg, qn, av, s, mp, adj and dn to random
    premises, closed by dd or by ud, mostly correct but with deliberate fallacies mixed in (ei to a
    used variable, ui or eg with capture, eg over two different terms, av to a clashing letter, ud on
    an ei variable, a wrong line number or rule name);
  * mutations of those generated derivations.

The oracle is independent of the checker: tests/predicate_oracle.countermodel, a finite-model search of
sizes 1 to 3 (phl245.logic.models.find_difference). Free variables are read under every assignment:
each one is replaced, across the whole argument, by a name letter used nowhere else, which is the
universal closure of the argument as a whole.
  * Every derivation the checker reports complete must have no countermodel.
  * Every accepted line justified by one ui, eg, qn or av step from one cited line must follow from
    that line in every small model under every assignment (ei is judged only through whole
    derivations).
A good share of the arguments must be invalid (have a countermodel), so that "never complete" is
tested. PHL245_FUZZ_VERBOSE=1 prints the numbers; PHL245_FUZZ_N sets how many of each source to make.
"""

import json
import os
import random
import re
import unittest

from phl245.logic import quantifier as qr
from phl245.logic.derivation import Options, check
from phl245.logic.syntax import (ALL, AND, IMP, OR, SOME, Bin, Name, Not, Pred, Quant, Var, parse, show,
                                 free_variables)
from tests.predicate_oracle import Unjudgeable, countermodel

FIXTURE = os.path.join(os.path.dirname(__file__), "fixtures", "board_derivations_predicate.json")
N = int(os.environ.get("PHL245_FUZZ_N", "500"))
VERBOSE = os.environ.get("PHL245_FUZZ_VERBOSE") == "1"
SEED = int(os.environ.get("PHL245_FUZZ_SEED", "20261207"))

PREDS = [("F", 1), ("G", 1), ("L", 2)]
NAMES = ["a", "b"]
PREMISE_BOUND = "xyz"
EG_BOUND = "xyzw"
EI_POOL = "ijkmn"
UI_FRESH = "uv"
RULE_WORDS = ["ui", "eg", "ei", "qn", "av", "ud", "dd", "cd", "id", "mp", "mt", "s", "adj", "add", "dn",
              "r", "bc", "cb", "mtp", "nc", "dm"]
STEP = re.compile(r"^\s*(pr\s*)?(\d+)\s+(ui|eg|qn|av)(/\S+)?\s*$", re.IGNORECASE)


# ------------------------------------------------------------------ random formulas and steps

def rand_formula(rng, depth, bound):
    terms = [Var(v) for v in bound] + [Name(n) for n in NAMES]
    r = rng.random()
    if depth == 0 or r < 0.25:
        name, k = rng.choice(PREDS)
        return Pred(name, tuple(rng.choice(terms) for _ in range(k)))
    if r < 0.4:
        return Not(rand_formula(rng, depth - 1, bound))
    if r < 0.6:
        return Bin(rng.choice([AND, OR, IMP]), rand_formula(rng, depth - 1, bound),
                   rand_formula(rng, depth - 1, bound))
    free = [v for v in PREMISE_BOUND if v not in bound]
    v = rng.choice(free or list(PREMISE_BOUND))
    return Quant(rng.choice([ALL, SOME]), v, binding_body(rng, depth - 1, bound + [v]))


def binding_body(rng, depth, bound):
    """A body in which the last bound variable occurs free (no empty quantifiers, as in the lectures)."""
    for _ in range(8):
        f = rand_formula(rng, depth, bound)
        if bound[-1] in free_variables(f):
            return f
    name, k = rng.choice(PREDS)
    return Pred(name, (Var(bound[-1]),) * k)


def rand_premise(rng):
    """Mostly quantified sentences, as in the lecture problems."""
    if rng.random() < 0.75:
        v = rng.choice(PREMISE_BOUND)
        f = Quant(rng.choice([ALL, SOME]), v, binding_body(rng, 2, [v]))
        if rng.random() < 0.15:
            f = Not(f)
        return f
    return rand_formula(rng, 3, [])


def generalize(rng, f, term, var, others=None, p=0.8):
    """f with some free occurrences of term (and, as a fallacy, of others) put as var, at atom level."""
    targets = {term} | set(others or ())

    def go(g, bound):
        if isinstance(g, Pred):
            args = []
            for t in g.args:
                if t in targets and not (qr.term_variables(t) & bound) and rng.random() < p:
                    args.append(Var(var))
                else:
                    args.append(t)
            return Pred(g.name, tuple(args))
        if isinstance(g, Not):
            return Not(go(g.sub, bound))
        if isinstance(g, Bin):
            return Bin(g.op, go(g.left, bound), go(g.right, bound))
        if isinstance(g, Quant):
            return Quant(g.q, g.var, go(g.sub, bound | {g.var}))
        return g
    return go(f, frozenset())


class Gen:
    """One forward derivation: rows (formula, justification), numbered from `first`."""

    def __init__(self, rng, mode):
        self.rng = rng
        self.mode = mode
        self.first = 3 if mode == "ud" else 2
        self.premises = [rand_premise(rng) for _ in range(rng.randint(1, 3))]
        self.rows = []                    # (Formula, justification)
        self.used = set()                 # variables put in by ei or by ui to a fresh variable
        self.ei_vars = []
        self.ui_vars = []
        self.fallacies = 0
        self.tainted = []                 # per row: a fallacy on it or on a line it rests on
        self.pending = False

    def items(self):
        out = [(f"pr{i}", f) for i, f in enumerate(self.premises, 1)]
        out += [(str(self.first + k), f) for k, (f, _j) in enumerate(self.rows)]
        return out

    def add(self, f, just):
        if f is None or len(show(f)) > 70:
            return False
        refs = [int(n) - self.first for n in re.findall(r"(?<!pr)\b\d+", just)]
        self.tainted.append(self.pending or any(0 <= r < len(self.rows) and self.tainted[r] for r in refs))
        self.pending = False
        self.rows.append((f, just))
        return True

    def cheat(self, p=0.18):
        if self.rng.random() < p:
            self.fallacies += 1
            self.pending = True
            return True
        return False

    def step(self):
        rng = self.rng
        self.pending = False
        items = self.items()
        ref, f = rng.choice(items)
        kind = rng.choice(["ui", "ui", "ei", "ei", "eg", "eg", "qn", "av", "s", "mp", "adj", "dn"])
        if kind == "ui" and isinstance(f, Quant) and f.q == ALL:
            terms = [Name(n) for n in NAMES] + [Var(v) for v in sorted(self.used)]
            fresh = [v for v in UI_FRESH if v not in self.used]
            if fresh:
                terms.append(Var(fresh[0]))
            if self.cheat():
                terms = [Var(v) for v in qr.bound_variables(f.sub)] or terms
            t = rng.choice(terms)
            if isinstance(t, Var) and t.name in UI_FRESH and t.name not in self.used:
                self.used.add(t.name)
                self.ui_vars.append(t.name)
            g = qr.substitute(f.sub, f.var, t)
            return self.add(g, f"{ref} ui" + (f"/{t}" if rng.random() < 0.3 else ""))
        if kind == "ei" and isinstance(f, Quant) and f.q == SOME:
            new = [v for v in EI_POOL if v not in self.used]
            if self.cheat(0.2) and self.used:
                v = rng.choice(sorted(self.used))
            elif new:
                v = new[0]
            else:
                return False
            if v not in self.used:
                self.used.add(v)
                self.ei_vars.append(v)
            return self.add(qr.substitute(f.sub, f.var, Var(v)), f"{ref} ei")
        if kind == "eg":
            terms = sorted(qr.formula_terms(f), key=str)
            if not terms:
                return False
            t = rng.choice(terms)
            letters = [v for v in EG_BOUND if v not in qr.all_variables(f)]
            others = None
            if self.cheat():
                choice = rng.random()
                if choice < 0.5:
                    letters = list(EG_BOUND)                      # may be bound or free in f already
                else:
                    others = terms                                # two different terms put as one
            if not letters:
                return False
            v = rng.choice(letters)
            body = generalize(rng, f, t, v, others)
            return self.add(Quant(SOME, v, body), f"{ref} eg")
        if kind == "qn":
            res = sorted(qr.qn_results(f) | (qr.qn_lumped(f) if self.cheat() else set()), key=show)
            return bool(res) and self.add(rng.choice(res), f"{ref} qn")
        if kind == "av" and isinstance(f, Quant):
            letters = list(EG_BOUND) if self.cheat() else [v for v in EG_BOUND
                                                           if v not in qr.all_variables(f.sub)]
            if not letters:
                return False
            v = rng.choice(letters)
            return self.add(Quant(f.q, v, qr.substitute(f.sub, f.var, Var(v))), f"{ref} av")
        if kind == "s" and isinstance(f, Bin) and f.op == AND:
            return self.add(rng.choice([f.left, f.right]), f"{ref} s")
        if kind == "dn" and isinstance(f, Not) and isinstance(f.sub, Not):
            return self.add(f.sub.sub, f"{ref} dn")
        if kind == "mp" and isinstance(f, Bin) and f.op == IMP:
            for r2, g in items:
                if g == f.left:
                    return self.add(f.right, f"{ref} {r2} mp")
            return False
        if kind == "adj":
            # most often a partner that shares a free variable (Fi, Gi: where ei to a used variable bites)
            share = [(r, g) for r, g in items if set(free_variables(g)) & set(free_variables(f)) and g != f]
            r2, g = rng.choice(share) if share and rng.random() < 0.7 else rng.choice(items)
            return self.add(Bin(AND, f, g), f"{ref} {r2} adj")
        return False

    def finish(self):
        """Pick a derived line and close: dd on it (after eg-ing away the variables ei and fresh ui put
        in), or ud over a variable it got by ui."""
        rng = self.rng
        if not self.rows:
            return None
        tainted = [k for k, t in enumerate(self.tainted) if t]
        # end on a line that rests on a fallacy half the time, so many arguments are invalid
        k = rng.choice(tainted) if tainted and rng.random() < 0.6 else rng.randrange(len(self.rows))
        f = self.rows[k][0]
        num = self.first + k
        ud_var = None
        if self.mode == "ud":
            free = [v for v in free_variables(f) if v in self.ui_vars]
            if self.cheat(0.25):
                free = [v for v in free_variables(f)]               # maybe an ei variable
            if not free:
                return None
            ud_var = rng.choice(free)
        for v in free_variables(f):
            if v == ud_var:
                continue
            if self.cheat(0.2):
                continue                                           # leave it free (conclusion clash)
            letters = [b for b in EG_BOUND if b not in qr.all_variables(f)]
            if not letters:
                return None
            g = Quant(SOME, letters[0], generalize(rng, f, Var(v), letters[0], p=1.0))
            if not self.add(g, f"{num} eg"):
                return None
            f = g
            num = self.first + len(self.rows) - 1
        if self.cheat(0.06):                                       # a wrong line number on the closing
            num = max(1, num - 1)
        rows = [(show(g), j) for g, j in self.rows]
        if ud_var is None:
            conc = f
            lines = [(f"Show {show(conc)}", "")] + rows + [("", f"{num} dd")]
        else:
            conc = Quant(ALL, ud_var, f)
            lines = ([(f"Show {show(conc)}", ""), (f"Show {show(f)}", "")] + rows
                     + [("", f"{num} dd"), ("", "2 ud")])
        if self.cheat(0.05) and len(lines) > 3:                    # a rule name changed
            i = rng.randrange(1, len(lines))
            text, just = lines[i]
            words = just.split()
            if words:
                words[-1] = rng.choice(RULE_WORDS)
                lines[i] = (text, " ".join(words))
        return {"premises": [show(p) for p in self.premises], "conclusion": show(conc), "lines": lines}


def generate(rng):
    while True:
        g = Gen(rng, rng.choice(["dd", "dd", "ud"]))
        for _ in range(rng.randint(2, 9)):
            for _try in range(6):
                if g.step():
                    break
        d = g.finish()
        if d is not None:
            return d


def two_place_body(rng):
    """A body in which both x and y occur free."""
    for _ in range(20):
        f = rand_formula(rng, 2, ["x", "y"])
        if {"x", "y"} <= set(free_variables(f)):
            return f
    return Pred("L", (Var("x"), Var("y")))


def fallacy(rng):
    """A classic fallacy written out as a finished-looking derivation on random bodies: ei to a used
    variable, ei then ud, the ∀∃ to ∃∀ swap, ui with capture, eg over two terms, ud on a variable free
    in an assumption, av to a clashing letter. Whether the argument is invalid is left to the oracle."""
    a, b = binding_body(rng, 2, ["x"]), binding_body(rng, 2, ["x"])
    c = two_place_body(rng)
    i, x, y = Var("i"), "x", "y"
    sub = qr.substitute
    kind = rng.randrange(7)
    if kind == 0:
        ai, bi = sub(a, x, i), sub(b, x, i)
        conc = Quant(SOME, x, Bin(AND, a, b))
        prem = [Quant(SOME, x, a), Quant(SOME, x, b)]
        lines = [(f"Show {show(conc)}", ""), (show(ai), "pr1 ei"), (show(bi), "pr2 ei"),
                 (show(Bin(AND, ai, bi)), "2 3 adj"), (show(conc), "4 eg dd")]
    elif kind == 1:
        prem, conc = [Quant(SOME, x, a)], Quant(ALL, x, a)
        lines = [(f"Show {show(conc)}", ""), (f"Show {show(a)}", ""), (show(a), "pr1 ei"), ("", "3 dd"),
                 ("", "2 ud")]
    elif kind == 2:
        ci = sub(c, y, i)
        prem, conc = [Quant(ALL, x, Quant(SOME, y, c))], Quant(SOME, y, Quant(ALL, x, c))
        lines = [(f"Show {show(conc)}", ""), (show(Quant(SOME, y, c)), "pr1 ui"), (show(ci), "2 ei"),
                 (f"Show {show(Quant(ALL, x, ci))}", ""), (f"Show {show(ci)}", ""), (show(ci), "3 r dd"),
                 ("", "5 ud"), (show(conc), "4 eg dd")]
    elif kind == 3:
        prem = [Quant(ALL, x, Quant(SOME, y, c))]
        conc = Quant(SOME, y, sub(c, x, Var(y)))
        lines = [(f"Show {show(conc)}", ""), (show(conc), rng.choice(["pr1 ui dd", "pr1 ui/y dd"]))]
    elif kind == 4:
        prem = [sub(sub(c, x, Name("a")), y, Name("b"))]
        conc = Quant(SOME, x, sub(c, y, Var(x)))
        lines = [(f"Show {show(conc)}", ""), (show(conc), "pr1 eg dd")]
    elif kind == 5:
        whole = Bin(IMP, a, Quant(ALL, x, a))
        prem, conc = [], Quant(ALL, x, whole)
        lines = [(f"Show {show(conc)}", ""), (f"Show {show(whole)}", ""), (show(a), "acd"),
                 (f"Show {show(Quant(ALL, x, a))}", ""), (f"Show {show(a)}", ""), (show(a), "3 r dd"),
                 ("", "5 ud"), ("", "4 cd"), ("", "2 ud")]
    else:
        prem = [Quant(ALL, x, Quant(SOME, y, c))]
        conc = Quant(ALL, y, Quant(SOME, y, sub(c, x, Var(y))))
        lines = [(f"Show {show(conc)}", ""), (show(conc), "pr1 av dd")]
    return {"premises": [show(p) for p in prem], "conclusion": show(conc), "lines": lines}


# ------------------------------------------------------------------ mutations (text level)

LETTERS = "abcijkuxyzw"


def mut_formula_text(rng, text):
    head = ""
    if text.startswith("Show"):
        head, text = text[:4] + " ", text[4:].lstrip()
    spots = [i for i, c in enumerate(text) if c.islower()]
    qs = [i for i, c in enumerate(text) if c in "∀∃"]
    r = rng.random()
    if r < 0.45 and spots:
        i = rng.choice(spots)
        text = text[:i] + rng.choice(LETTERS) + text[i + 1:]
    elif r < 0.65 and spots:
        c = text[rng.choice(spots)]
        text = text.replace(c, rng.choice(LETTERS))
    elif r < 0.85 and qs:
        i = rng.choice(qs)
        text = text[:i] + ("∃" if text[i] == "∀" else "∀") + text[i + 1:]
    elif text:
        text = ("∼" + text) if rng.random() < 0.5 else text.replace("∼", "", 1)
    return head + text


def mutate(rng, d, argument=False):
    """1 to 3 random changes. With argument=True the first change is to a premise or the conclusion:
    the conclusion is changed with every line that has the same sentence (its show line, and the line
    that closes it), so the derivation stays close to a finished one for an argument that is often
    invalid."""
    d = {"premises": list(d["premises"]), "conclusion": d["conclusion"], "lines": [list(x) for x in d["lines"]]}
    for n in range(rng.randint(1, 3)):
        kind = rng.choice(["formula", "formula", "formula", "cite", "rule", "term", "drop", "repeat",
                           "conclusion", "premise"])
        if argument and n == 0:
            kind = rng.choice(["conclusion", "conclusion", "premise"])
        lines = d["lines"]
        if kind == "formula":
            i = rng.randrange(len(lines))
            if lines[i][0]:
                lines[i][0] = mut_formula_text(rng, lines[i][0])
        elif kind == "cite":
            cands = [i for i, (_f, j) in enumerate(lines) if re.search(r"\d", j)]
            if cands:
                i = rng.choice(cands)
                nums = list(re.finditer(r"\d+", lines[i][1]))
                m = rng.choice(nums)
                n = max(1, int(m.group()) + rng.choice([-2, -1, 1, 2]))
                lines[i][1] = lines[i][1][:m.start()] + str(n) + lines[i][1][m.end():]
        elif kind == "rule":
            cands = [i for i, (_f, j) in enumerate(lines) if re.search(r"[A-Za-z]{1,3}", j)]
            if cands:
                i = rng.choice(cands)
                words = list(re.finditer(r"(?<![/A-Za-z])[A-Za-z]+", lines[i][1]))
                words = [w for w in words if w.group().lower() not in ("pr", "p")]
                if words:
                    w = rng.choice(words)
                    lines[i][1] = lines[i][1][:w.start()] + rng.choice(RULE_WORDS) + lines[i][1][w.end():]
        elif kind == "term":
            cands = [i for i, (_f, j) in enumerate(lines) if re.search(r"(?i)\b(ui|ei)\b", j)]
            if cands:
                i = rng.choice(cands)
                t = rng.choice(["a", "b", "i", "j", "k", "x", "y", "u", "a(i)", "b(x)"])
                lines[i][1] = re.sub(r"(?i)\b(ui|ei)(/\S+)?", lambda m: f"{m.group(1)}/{t}", lines[i][1], count=1)
        elif kind == "drop" and len(lines) > 2:
            del lines[rng.randrange(1, len(lines))]
        elif kind == "repeat" and len(lines) > 2:
            i = rng.randrange(1, len(lines))
            lines.insert(i, list(lines[i]))
        elif kind == "conclusion":
            old = d["conclusion"]
            new = mut_formula_text(rng, old)
            d["conclusion"] = new
            try:
                was = parse(old)
            except Exception:
                was = None
            for line in lines:
                text = line[0][4:].strip() if line[0].startswith("Show") else line[0]
                try:
                    same = was is not None and text and parse(text) == was
                except Exception:
                    same = False
                if same:
                    line[0] = ("Show " + new) if line[0].startswith("Show") else new
        elif kind == "premise" and d["premises"]:
            i = rng.randrange(len(d["premises"]))
            d["premises"][i] = mut_formula_text(rng, d["premises"][i])
    d["lines"] = [tuple(x) for x in d["lines"]]
    return d


# ------------------------------------------------------------------ the test

class Stats:
    def __init__(self):
        self.made = self.unparsable = self.unjudgeable = 0
        self.complete = self.invalid = self.invalid_rejected = 0
        self.steps_checked = 0
        self.by_source = {}


def judge(arg, cache):
    if arg not in cache:
        premises, conclusion = arg
        try:
            cache[arg] = countermodel([parse(p) for p in premises], parse(conclusion))
        except Unjudgeable:
            cache[arg] = "unjudgeable"
    return cache[arg]


def step_failures(d, rep, premises):
    """Accepted single-step ui/eg/qn/av lines whose cited line does not imply them."""
    out, checked = [], 0
    for res, (text, just) in zip(rep.lines, d["lines"]):
        if not res.ok or res.kind != "line" or res.formula is None:
            continue
        m = STEP.match(just)
        if not m:
            continue
        n = int(m.group(2))
        if m.group(1):
            if not 1 <= n <= len(premises):
                continue
            src = premises[n - 1]
        else:
            if not 1 <= n <= len(rep.lines) or rep.lines[n - 1].formula is None:
                continue
            src = rep.lines[n - 1].formula
        try:
            found = countermodel([src], res.formula)
        except Unjudgeable:
            continue
        checked += 1
        if found is not None:
            out.append((res.number, just, show(src), show(res.formula)))
    return out, checked


class PredicateSoundnessFuzz(unittest.TestCase):
    def test_complete_derivations_are_valid_arguments(self):
        rng = random.Random(SEED)
        with open(FIXTURE, encoding="utf-8") as f:
            fixtures = [{"premises": e["premises"], "conclusion": e["conclusion"],
                         "lines": [tuple(x) for x in e["lines"]]} for e in json.load(f)]
        generated = [generate(rng) for _ in range(N)]
        sources = [("fixture", d) for d in fixtures]
        sources += [("fixture-mutant", mutate(rng, rng.choice(fixtures))) for _ in range(N)]
        sources += [("generated", d) for d in generated]
        sources += [("generated-mutant", mutate(rng, rng.choice(generated))) for _ in range(N)]
        sources += [("fallacy", fallacy(rng)) for _ in range(N // 2)]
        proofs = fixtures + generated
        sources += [("argument-mutant", mutate(rng, rng.choice(proofs), argument=True)) for _ in range(N)]

        st, cache, problems = Stats(), {}, []
        for source, d in sources:
            st.made += 1
            by = st.by_source.setdefault(source, [0, 0, 0])
            by[0] += 1
            try:
                premises = [parse(p) for p in d["premises"]]
                conclusion = parse(d["conclusion"])
            except Exception:
                st.unparsable += 1
                continue
            rep = check(premises, conclusion, list(d["lines"]), Options(rules="all"))
            verdict = judge((tuple(d["premises"]), d["conclusion"]), cache)
            if verdict == "unjudgeable":
                st.unjudgeable += 1
            elif verdict is not None:
                st.invalid += 1
                by[2] += 1
                if not rep.complete:
                    st.invalid_rejected += 1
            if rep.complete:
                st.complete += 1
                by[1] += 1
                if verdict not in (None, "unjudgeable"):
                    problems.append(("complete but invalid", source, d))
            bad, n = step_failures(d, rep, premises)
            st.steps_checked += n
            for b in bad:
                problems.append(("unsound step", source, b, d))

        if VERBOSE:
            print(f"\npredicate fuzz: {st.made} derivations ({', '.join(f'{k} {v[0]}' for k, v in st.by_source.items())}); "
                  f"{st.complete} complete; {st.invalid} arguments with a countermodel, all {st.invalid_rejected} "
                  f"of them not complete; {st.unparsable} with a premise or conclusion that does not parse; "
                  f"{st.unjudgeable} not judgeable; {st.steps_checked} accepted ui/eg/qn/av lines checked "
                  f"in every small model")
            for k, (made, done, inval) in st.by_source.items():
                print(f"  {k}: {made} made, {done} complete, {inval} invalid arguments")
        self.assertEqual(problems, [])
        judged = st.made - st.unparsable - st.unjudgeable
        self.assertGreater(st.complete, st.made // 8)                 # the generator does make proofs
        self.assertGreater(st.invalid, judged // 5)                   # and a good share of invalid ones
        self.assertGreater(st.steps_checked, 2 * N)


if __name__ == "__main__":
    unittest.main()
