"""Soundness fuzz test for the derivation checker (review gate3c, decision: soundness first).

Random derivations over the letters P, Q, R are checked, and every verdict is compared with a truth
table computed here, independently of the checker and of phl245.logic.semantics:
  * every accepted line with a sentence follows from the premises plus the assumptions of the show
    lines open at that line;
  * every show line the checker cancels follows from the premises plus the assumptions of the show
    lines open around it;
  * every derivation reported complete is for a valid argument.
The generator writes combined lines (several rules, citations written early), add in the middle of a
line, sl/sr, the textbook's bare "pr" and "pr 4 id", premises written out, repeats on closing rows and
blank closing rows, plus random mistakes. Seeded, so a failure can be reproduced.
"""

import itertools
import random
import unittest

from phl245.logic.derivation import ARITY, Options, all_results, check
from phl245.logic.generate import random_formula
from phl245.logic.syntax import AND, IFF, IMP, OR, Atom, Bin, Not, show, subformulas

LETTERS = "PQR"
ROWS = [dict(zip(LETTERS, vals)) for vals in itertools.product([True, False], repeat=3)]


def value(f, row):
    if isinstance(f, Atom):
        return row[f.name]
    if isinstance(f, Not):
        return not value(f.sub, row)
    a, b = value(f.left, row), value(f.right, row)
    return {AND: a and b, OR: a or b, IMP: (not a) or b, IFF: a == b}[f.op]


def follows(given, f):
    return all(value(f, row) for row in ROWS if all(value(g, row) for g in given))


RULES = [r for r in ARITY if r != "r"] + ["r"]
ASSUMPTIONS = ("asscd", "assid", "acd", "aid")


def is_assumption(just):
    return just.lower().replace(" ", "") in ASSUMPTIONS


def ref_text(rng, ref):
    if isinstance(ref, tuple):
        return rng.choice([f"pr{ref[1]}", f"pr{ref[1]}", f"P{ref[1]}", f"premise {ref[1]}"])
    return str(ref)


class Generator:
    """Builds derivations line by line. The checker's report on the lines so far is used only to steer
    the generator towards lines that might be accepted (so that closings and complete derivations are
    reached often); the verdicts themselves are judged by `audit`, which never trusts the checker."""

    def __init__(self, rng):
        self.rng = rng

    def formula(self, depth=2):
        return random_formula(self.rng, LETTERS, depth)

    def forward(self, premises):
        """A sentence that follows from the premises by one or two rules, when one is found."""
        rng = self.rng
        pool = list(premises)
        for _ in range(rng.randint(1, 2)):
            rule = rng.choice(RULES)
            arity = rng.choice(ARITY[rule])
            if len(pool) < arity:
                continue
            ins = rng.sample(pool, arity)
            outs = ({Bin(OR, ins[0], self.formula(1))} if rule == "add" else all_results(rule, ins))
            if outs:
                pool.append(rng.choice(sorted(outs, key=show)))
        return pool[-1] if pool else self.formula()

    def derivation(self, opts):
        rng = self.rng
        premises = [self.formula() for _ in range(rng.randint(0, 3))]
        pick = rng.random()
        if pick < 0.4 or not premises:
            conclusion = self.formula()
        elif pick < 0.65:
            conclusion = self.forward(premises)
        elif pick < 0.75:
            conclusion = rng.choice(list(subformulas(rng.choice(premises))))
        else:
            conclusion = Bin(IMP, self.formula(1), self.forward(premises))
        lines = [("Show " + show(conclusion), "")]
        rep = check(premises, conclusion, lines, opts)
        for _ in range(rng.randint(2, 15)):
            if rep.complete and rng.random() < 0.9:
                break
            for attempt in range(2):
                cand = self.line(premises, lines, rep)
                new = check(premises, conclusion, lines + [cand], opts)
                if new.lines[-1].ok or rng.random() < 0.2:
                    break
            lines.append(cand)
            rep = new
        return premises, conclusion, lines, rep

    def line(self, premises, lines, rep):
        rng = self.rng
        number = len(lines) + 1
        res = {r.number: r for r in rep.lines}
        avail = [(n, r.formula) for n, r in res.items()
                 if r.ok and r.formula is not None and n not in rep.boxed
                 and not (r.kind == "show" and n not in rep.cancelled)]
        open_shows = [r.number for r in rep.lines if r.ok and r.kind == "show" and r.number not in rep.cancelled]
        prem = [(("pr", i + 1), f) for i, f in enumerate(premises)]
        srcs = avail + prem
        if not open_shows:
            return (show(self.formula()), rng.choice(["pr1", "r", "1 r"]))
        top = open_shows[-1]
        goal = res[top].formula
        under = [(n, f) for n, f in avail if n > top]
        assumed = any(is_assumption(lines[n - 1][1]) and res[n].ok for n, _f in under)
        moves = []
        same = [n for n, f in under if f == goal]
        if same:
            n = rng.choice(same)
            moves += [("", f"{n} dd")] * 3 + [(show(goal), f"{n} r dd")]
        if isinstance(goal, Bin) and goal.op == IMP:
            cons = [n for n, f in under if f == goal.right]
            if cons:
                moves += [("", f"{rng.choice(cons)} cd")] * 3
        outside = [(r, f) for r, f in avail if r < top and f in (goal, getattr(goal, "right", None))] + \
                  [(r, f) for r, f in prem if f in (goal, getattr(goal, "right", None))]
        if outside:
            r, f = rng.choice(outside)
            moves += [("", f"{ref_text(rng, r)} r {'dd' if f == goal else 'cd'}"),
                      ("", f"{ref_text(rng, r)} {'dd' if f == goal else 'cd'}")]
        pairs = [(a, b) for a, fa in under + prem for b, fb in under + prem
                 if fa == Not(fb) and a != b]
        if pairs:
            a, b = rng.choice(pairs)
            moves += [("", f"{ref_text(rng, a)} {ref_text(rng, b)} id")] * 3
            far = [(n, f) for n, f in avail if n < top]
            if far:
                n, f = rng.choice(far)
                partner = [m for m, g in under if g == Not(f) or f == Not(g)]
                if partner:
                    moves += [("", f"{n} r {partner[0]} id"), ("", f"{partner[0]} {n} r id")]
        if not assumed:
            if isinstance(goal, Bin) and goal.op == IMP:
                moves += [(show(goal.left), rng.choice(["ass cd", "ACD"]))] * 2
            neg = goal.sub if isinstance(goal, Not) and rng.random() < 0.5 else Not(goal)
            moves += [(show(neg), rng.choice(["ass id", "aid"]))] * 2
        r = rng.random()
        if moves and r < 0.45:
            return rng.choice(moves)
        if r < 0.55:                                       # a new show line
            f = rng.choice([self.formula(), goal.right if isinstance(goal, Bin) else self.formula(),
                            rng.choice(srcs)[1] if srcs else self.formula(), Not(self.formula(1))])
            return ("Show " + show(f), "")
        if r < 0.63 and premises:                          # a premise written out
            i = rng.randrange(len(premises))
            f = premises[i] if rng.random() < 0.85 else self.formula()
            just = rng.choice([f"pr{i + 1}", "pr", f"P{i + 1}", "pr"])
            if rng.random() < 0.3 and under:
                m, g = rng.choice(under)
                just = rng.choice([f"pr {m} id", f"pr{i + 1} {m} id", f"pr {i + 1} id"])
            return (show(f), just)
        if r < 0.68:                                       # a random closing row (often wrong)
            refs = [n for n, _f in avail] + [r_ for r_, _f in prem] or [1]
            a, b = rng.choice(refs), rng.choice(refs)
            t = lambda x: ref_text(rng, x)
            return ("", rng.choice([f"{t(a)} dd", f"{t(a)} r dd", f"{t(a)} cd", f"{t(a)} {t(b)} id",
                                    f"{t(a)} r {t(b)} id", f"{t(a)} r {t(b)} r id", f"{t(a)} id",
                                    f"{t(a)} {t(b)} mp dd"]))
        if r < 0.74:
            special = self.add_then_rule(srcs)
            if special:
                return self.with_closing(special[0], special[1], goal, under)
        if r < 0.86:
            found = self.patterns(srcs)
            if found:
                f, tokens = rng.choice(found)
                if rng.random() < 0.1:
                    f = self.formula()
                return self.with_closing(f, tokens, goal, under)
        return self.derived(srcs, goal, under)

    def patterns(self, srcs):
        """Combined lines in the shapes the lecturer writes: 6 sl, 6 s 9 mp, 3 6 dn mt, 4 dn 5 mp."""
        rng = self.rng
        t = lambda ref: ref_text(rng, ref)
        out = []
        for ref, f in srcs:
            if isinstance(f, Bin) and f.op == AND:
                side = rng.choice(["sl", "sr", "s"])
                part = f.right if side == "sr" or (side == "s" and rng.random() < 0.5) else f.left
                if rng.random() < 0.15:
                    part = f.left if part == f.right else f.right       # the wrong side, sometimes
                out.append((part, [t(ref), side]))
                for ref2, g in srcs:
                    if isinstance(g, Bin) and g.op == IMP and g.left in (f.left, f.right):
                        sd = "sl" if g.left == f.left else "sr"
                        out.append((g.right, [t(ref), rng.choice([sd, "s"]), t(ref2), "mp"]))
            if isinstance(f, Bin) and f.op == IMP and isinstance(f.right, Not):
                for ref2, g in srcs:
                    if g == f.right.sub:
                        out.append((Not(f.left), [t(ref), t(ref2), "dn", "mt"]))
                        out.append((Not(f.left), [t(ref2), "dn", t(ref), "mt"]))
            if isinstance(f, Not) and isinstance(f.sub, Not):
                for ref2, g in srcs:
                    if isinstance(g, Bin) and g.op == IMP and g.left == f.sub.sub:
                        out.append((g.right, [t(ref), "dn", t(ref2), "mp"]))
        return out

    def add_then_rule(self, srcs):
        """add in the middle of a line, as the textbook's "2 add pr3 mp"."""
        rng = self.rng
        found = []
        for ref, f in srcs:
            if isinstance(f, Bin) and f.op == IMP and isinstance(f.left, Bin) and f.left.op == OR:
                for ref2, g in srcs:
                    if g in (f.left.left, f.left.right):
                        found.append((ref2, ref, f))
        if not found:
            return None
        ref2, ref, f = rng.choice(found)
        order = rng.random() < 0.5
        tokens = [ref_text(rng, ref2), "add", ref_text(rng, ref), "mp"] if order else \
                 [ref_text(rng, ref), ref_text(rng, ref2), "add", "mp"]
        return f.right if rng.random() < 0.9 else self.formula(), tokens

    def derived(self, srcs, goal, under):
        rng = self.rng
        tokens, pool, cited = [], [], []
        for _ in range(rng.choice([1, 1, 2, 2, 2, 3])):
            rule = rng.choice(RULES)
            arity = rng.choice(ARITY[rule])
            while len(pool) < arity and srcs:              # cite what the rule needs
                ref, f = rng.choice(srcs)
                tokens.append(ref_text(rng, ref))
                pool.append(f)
                cited.append(f)
            if rng.random() < 0.15 and srcs:               # a citation written early
                ref, f = rng.choice(srcs)
                tokens.append(ref_text(rng, ref))
                pool.append(f)
                cited.append(f)
            if len(pool) < arity:
                break
            inputs = rng.sample(pool, arity)
            for f in inputs:
                pool.remove(f)
            if rule == "add":
                others = [self.formula(1)] + cited
                other = rng.choice(others)
                out = {Bin(OR, inputs[0], other), Bin(OR, other, inputs[0])}
            else:
                out = all_results(rule, inputs)
            name = rule
            if rule == "s":
                name = rng.choice(["s", "sl", "sr", "S"])
            if rng.random() < 0.07:
                name = rng.choice(RULES)                   # a wrong rule name
            tokens.append(name)
            pool.append(rng.choice(sorted(out, key=show)) if out else self.formula())
        f = pool[-1] if pool else self.formula()
        if rng.random() < 0.1 or len(pool) != 1:
            f = rng.choice([self.formula(), f, Not(f)])
        return self.with_closing(f, tokens, goal, under)

    def with_closing(self, f, tokens, goal, under):
        rng = self.rng
        tokens = list(tokens) or ["r"]
        r = rng.random()
        if f == goal and r < 0.7:
            tokens.append("dd")
        elif isinstance(goal, Bin) and goal.op == IMP and f == goal.right and r < 0.7:
            tokens.append("cd")
        elif r < 0.3:
            partner = [n for n, g in under if g == Not(f) or f == Not(g)]
            if partner and rng.random() < 0.6:
                tokens += [str(rng.choice(partner)), "id"]
            elif under and rng.random() < 0.5:
                tokens += [str(rng.choice(under)[0]), rng.choice(["r", ""]), "id"]
            else:
                tokens.append(rng.choice(["id", "dd", "cd"]))
        return (show(f), " ".join(t for t in tokens if t))


def audit(premises, conclusion, lines, report):
    """Compare a report with the truth table. Returns a list of problems (empty when sound)."""
    problems = []
    open_shows = []                                    # [line number, its assumption or None]
    for (ftext, jtext), res in zip(lines, report.lines):
        if not res.ok:
            continue
        given = list(premises) + [a for _n, a in open_shows if a is not None]
        if res.kind == "show":
            open_shows.append([res.number, None])
            continue
        if res.formula is not None:
            if is_assumption(jtext):
                if not open_shows or open_shows[-1][1] is not None:
                    problems.append((res.number, "assumption accepted with no show free for it"))
                else:
                    open_shows[-1][1] = res.formula
            elif not follows(given, res.formula):
                problems.append((res.number, "accepted line does not follow", show(res.formula)))
        if res.closes is not None:
            if not open_shows or open_shows[-1][0] != res.closes:
                problems.append((res.number, "closed a show that is not the innermost open one"))
                continue
            n, _a = open_shows.pop()
            outer = list(premises) + [a for _n, a in open_shows if a is not None]
            if not follows(outer, res_formula(report, n)):
                problems.append((res.number, "cancelled a show that does not follow", n))
    if report.complete:
        if open_shows:
            problems.append(("complete with open shows",))
        if not follows(premises, conclusion):
            problems.append(("complete for an invalid argument",))
    return problems


def words(just):
    return just.lower().split()


def rule_count(just):
    return sum(1 for w in words(just) if w in ARITY or w in ("sl", "sr"))


FEATURES = {
    "combined": lambda f, j: f and rule_count(j) > 1,
    "middle add": lambda f, j: "add" in words(j) and rule_count(j[j.lower().index("add") + 3:]) > 0,
    "bare pr": lambda f, j: words(j)[:1] == ["pr"],
    "sl/sr": lambda f, j: bool({"sl", "sr"} & set(words(j))),
    "repeat on a closing row": lambda f, j: "r" in words(j) and words(j)[-1] in ("dd", "cd", "id"),
    "blank closing": lambda f, j: not f,
}


def res_formula(report, n):
    return report.lines[n - 1].formula


CASES = 2000
import os
VERBOSE = bool(os.environ.get("FUZZ_VERBOSE"))


class SoundnessFuzz(unittest.TestCase):
    def test_random_derivations_are_never_accepted_unsoundly(self):
        rng = random.Random(20261207)
        gen = Generator(rng)
        stats = dict(cases=0, accepted=0, closings=0, complete=0, invalid=0)
        stats.update({name: 0 for name in FEATURES})
        for case in range(CASES):
            opts = Options(rules=rng.choice(["all", "all", "basic"]),
                           assumption_right_after_show=rng.random() < 0.2,
                           allow_ass_id=rng.random() < 0.9, allow_ass_cd=rng.random() < 0.9)
            premises, conclusion, lines, report = gen.derivation(opts)
            problems = audit(premises, conclusion, lines, report)
            self.assertEqual(problems, [], (case, [show(p) for p in premises], show(conclusion), lines,
                                            [(r.number, r.ok, r.message) for r in report.lines]))
            stats["cases"] += 1
            stats["accepted"] += sum(1 for r in report.lines if r.ok and r.kind == "line")
            stats["closings"] += sum(1 for r in report.lines if r.closes)
            stats["complete"] += report.complete
            stats["invalid"] += not follows(premises, conclusion)
            for name, test in FEATURES.items():
                stats[name] += sum(1 for (f, j), r in zip(lines, report.lines)
                                   if r.ok and r.kind != "show" and test(f, j))
        # the generator must actually reach the cases the test is about
        self.assertGreater(stats["accepted"], 3000, stats)
        self.assertGreater(stats["closings"], 500, stats)
        self.assertGreater(stats["complete"], 100, stats)
        self.assertGreater(stats["invalid"], 400, stats)
        for name in FEATURES:
            self.assertGreater(stats[name], 20, (name, stats))
        print(stats) if VERBOSE else None

    def test_hand_picked_unsound_lines_are_rejected(self):
        cases = [
            (["P∨Q"], "P", [("Show P", ""), ("P", "pr1 s dd")]),
            (["P"], "Q", [("Show Q", ""), ("Q", "pr1 add dd")]),
            (["P"], "P∧Q", [("Show P∧Q", ""), ("P∧Q", "pr1 add adj dd")]),
            (["P→Q"], "Q", [("Show Q", ""), ("Q", "pr1 pr1 mp dd")]),
            (["P", "P→Q"], "R", [("Show R", ""), ("Q", "pr1 pr2 mp"), ("", "2 dd")]),
            (["P∧Q"], "Q", [("Show Q", ""), ("Q", "pr1 sl dd")]),
            (["P"], "Q", [("Show Q", ""), ("Q", "pr")]),
            (["P"], "Q", [("Show Q", ""), ("", "pr1 dd")]),
            (["Q"], "P→Q", [("Show P→Q", ""), ("", "pr1 cd")]),
            (["P"], "Q", [("Show Q", ""), ("∼Q", "aid"), ("", "pr 2 id")]),
        ]
        for premises, conclusion, lines in cases:
            from phl245.logic.syntax import parse
            rep = check([parse(p) for p in premises], parse(conclusion), lines)
            self.assertFalse(rep.complete, lines)


if __name__ == "__main__":
    unittest.main()
