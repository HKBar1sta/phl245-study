"""Hardening of the predicate symbolization grader (review gate3g): evaluate() with vacuous quantifiers,
memoization and a work budget, the AST boundary of the decision functions, the drill cache and the limit
on alternatives, sentence-letters-only schemes, and operation symbols and identity in drills."""
import itertools
import random
import time
import unittest
from unittest import mock

from phl245.logic import models, practice
from phl245.logic.models import (MAX_DEPTH, Model, TooDeepError, WorkExceeded, decide_monadic, evaluate,
                                 find_difference, is_monadic)
from phl245.logic.practice import (MAX_ALTERNATIVES, is_predicate_drill, judge_drill,
                                   judge_predicate_symbolization, parse_scheme, scheme_problems,
                                   scheme_rows)
from phl245.logic.syntax import (ALL, AND, IFF, IMP, OR, SOME, Atom, Bin, Eq, Name, Not, Op, Pred, Quant,
                                 Var, parse, show)
from tests.test_validate_content import unit_file
from tests.test_validate_predicate import pdrill, reviewed
from tools import validate_content as vc


def judge(text, drill):
    return judge_predicate_symbolization(text, drill)


# ------------------------------------------------------------- evaluate against a naive evaluator

def naive_term(t, m, env):
    if isinstance(t, Var):
        return env[t.name]
    if isinstance(t, Name):
        return m.names[t.name]
    return m.ops[t.name][tuple(naive_term(s, m, env) for s in t.args)]


def naive(f, m, env):
    """Every quantifier tries every member, nothing is skipped or remembered."""
    if isinstance(f, Atom):
        return m.atoms[f.name]
    if isinstance(f, Pred):
        return tuple(naive_term(t, m, env) for t in f.args) in m.preds[f.name]
    if isinstance(f, Eq):
        return naive_term(f.left, m, env) == naive_term(f.right, m, env)
    if isinstance(f, Not):
        return not naive(f.sub, m, env)
    if isinstance(f, Bin):
        a, b = naive(f.left, m, env), naive(f.right, m, env)
        return {AND: a and b, OR: a or b, IMP: (not a) or b, IFF: a == b}[f.op]
    values = [naive(f.sub, m, {**env, f.var: d}) for d in range(m.size)]
    return all(values) if f.q == ALL else any(values)


PREDS = [("F", 1), ("G", 1), ("L", 2), ("M", 3)]
OPS = [("f", 1), ("g", 2)]


def random_term(rng, bound, depth=2):
    pool = [Var(v) for v in bound] + [Name("a"), Name("b")]
    if depth and rng.random() < 0.3:
        name, k = rng.choice(OPS)
        return Op(name, tuple(random_term(rng, bound, depth - 1) for _ in range(k)))
    return rng.choice(pool)


def random_formula(rng, depth, bound):
    if depth == 0 or rng.random() < 0.2:
        kind = rng.random()
        if kind < 0.1:
            return Atom("P")
        if kind < 0.3:
            return Eq(random_term(rng, bound), random_term(rng, bound))
        letter, k = rng.choice(PREDS)
        return Pred(letter, tuple(random_term(rng, bound) for _ in range(k)))
    kind = rng.random()
    if kind < 0.15:
        return Not(random_formula(rng, depth - 1, bound))
    if kind < 0.6:
        var = rng.choice("xyz")          # often unused in the body, often shadowing an outer variable
        return Quant(rng.choice((ALL, SOME)), var, random_formula(rng, depth - 1, tuple(bound) + (var,)))
    return Bin(rng.choice((AND, OR, IMP, IFF)), random_formula(rng, depth - 1, bound),
               random_formula(rng, depth - 1, bound))


def random_model(rng):
    n = rng.randint(1, 3)
    return Model(n, {p: {t for t in itertools.product(range(n), repeat=k) if rng.random() < 0.5}
                     for p, k in PREDS},
                 {"P": rng.random() < 0.5}, {"a": rng.randrange(n), "b": rng.randrange(n)},
                 {o: {t: rng.randrange(n) for t in itertools.product(range(n), repeat=k)} for o, k in OPS})


class EvaluateAgainstNaive(unittest.TestCase):
    def test_random_sentences(self):
        rng = random.Random(2451)
        for _ in range(1500):
            f = random_formula(rng, rng.randint(1, 6), ())
            m = random_model(rng)
            self.assertEqual(evaluate(f, m), naive(f, m, {}), show(f))

    def test_random_formulas_with_a_free_variable(self):
        rng = random.Random(2452)
        for _ in range(600):
            f = random_formula(rng, rng.randint(1, 5), ("w",))
            m = random_model(rng)
            d = rng.randrange(m.size)
            self.assertEqual(evaluate(f, m, {"w": d}), naive(f, m, {"w": d}), show(f))

    def test_vacuous_and_shadowing_cases(self):
        m = Model(3, {"F": {0, 1}, "G": {2}})
        for text, want in [("∀x∀x∀x∃xGx", True), ("∃y∀y∃y Fy", True), ("∀x∀y∀z Fx", False),
                           ("∀x(Fx → ∃x Gx)", True), ("∃x(Gx ∧ ∀x Fx)", False),
                           ("∀x∃y(Fx ∧ ∃x Gx)", False)]:
            self.assertEqual(evaluate(parse(text), m), want, text)
            self.assertEqual(naive(parse(text), m, {}), want, text)

    def test_many_vacuous_quantifiers_are_linear(self):
        m = Model(2, {"C": {0}})
        for n in (20, 98):
            start = time.perf_counter()
            self.assertFalse(evaluate(parse("∀y" * n + "∀xCx"), m))
            self.assertTrue(evaluate(parse("∃y" * n + "∃xCx"), m))
            self.assertLess(time.perf_counter() - start, 0.5, n)

    def test_work_budget(self):
        m = Model(3, {"F": {0, 1, 2}})
        f = parse("∀x∀y∀z∀w(Fx ∧ Fy ∧ Fz ∧ Fw)")               # 3^4 combinations: it is true
        self.assertTrue(evaluate(f, m))
        with self.assertRaises(WorkExceeded):
            evaluate(f, m, work=50)
        self.assertTrue(evaluate(f, m, work=100_000))
        self.assertNotIsInstance(WorkExceeded("x"), ValueError)


# --------------------------------------------------------------------------- the AST boundary

def chain(n, make=lambda sub: Quant(ALL, "x", sub), leaf=Atom("P")):
    f = leaf
    for _ in range(n):
        f = make(f)
    return f


class AstBoundary(unittest.TestCase):
    def bad_asts(self):
        yield Quant("?", "x", parse("∃y(Fx ∧ Fy)"))        # passes the old fragment checks
        yield Quant("?", "x", Atom("P"))                    # flat; used to fail late with ValueError
        yield Bin("?", Atom("P"), Atom("Q"))
        yield Not("P")
        yield Pred("F", ())
        yield Pred("F", ("x",))
        yield Op("f", ())
        yield "P"
        yield None

    def test_unknown_tags_are_rejected_everywhere(self):
        good = Atom("P")
        for bad in self.bad_asts():
            for call in (lambda: decide_monadic(bad, good), lambda: decide_monadic(good, bad),
                         lambda: is_monadic(bad), lambda: find_difference(bad, good),
                         lambda: find_difference(good, bad),
                         lambda: evaluate(bad, Model(1, atoms={"P": True}))):
                with self.assertRaises(ValueError):
                    call()

    def test_too_deep(self):
        deep = chain(1000)
        other = Atom("P")
        decision = decide_monadic(deep, other)
        self.assertEqual(decision.verdict, "too_big")
        self.assertIn(str(MAX_DEPTH), decision.info["reason"])
        for call in (lambda: find_difference(deep, other), lambda: evaluate(deep, Model(1, atoms={"P": True})),
                     lambda: is_monadic(deep)):
            with self.assertRaises(TooDeepError):
                call()
        self.assertTrue(issubclass(TooDeepError, ValueError))
        # a deep chain of binary connectives too
        wide = chain(1000, lambda sub: Bin(AND, sub, Atom("P")))
        self.assertEqual(decide_monadic(wide, other).verdict, "too_big")

    def test_the_limit_is_exact_and_covers_every_parsed_sentence(self):
        m = Model(1, atoms={"P": True})
        self.assertTrue(evaluate(chain(MAX_DEPTH - 1), m))          # Quant chain, depth 200 with the atom
        with self.assertRaises(TooDeepError):
            evaluate(chain(MAX_DEPTH), m)
        # the parser allows 200 symbols; nothing it reads is deeper than MAX_DEPTH
        for text in ["∼" * 199 + "P", "P" + "∧P" * 99, "∀x" * 99 + "P"]:
            f = parse(text)
            self.assertTrue(evaluate(f, Model(1, atoms={"P": True})) in (True, False))
            self.assertEqual(decide_monadic(f, Atom("P")).verdict in ("equivalent", "different"), True)

    def test_a_node_shared_by_two_parents_is_walked_once(self):
        f = Atom("P")
        for _ in range(60):                                     # 2^60 paths, 61 distinct nodes
            f = Bin(AND, f, f)
        self.assertEqual(len(models.check_ast(f)), 61)


# ----------------------------------------------------------------------------- recheck budget

class RecheckBudget(unittest.TestCase):
    KEY = {"id": "rb", "scheme": {"C1": "{1} is cute"}, "answer": "∀xCx"}

    def test_decision_says_too_big_when_the_model_cannot_be_confirmed(self):
        with mock.patch.object(models, "RECHECK_WORK", 1):
            decision = decide_monadic(parse("∃xCx"), parse("∀xCx"))
        self.assertEqual(decision.verdict, "too_big")
        self.assertEqual(decide_monadic(parse("∃xCx"), parse("∀xCx")).verdict, "different")

    def test_search_does_not_use_a_model_it_cannot_confirm(self):
        a, b = parse("∃xCx"), parse("∀xCx")
        with mock.patch.object(models, "RECHECK_WORK", 1):
            found, coverage = find_difference(a, b)
        self.assertIsNone(found)
        self.assertFalse(coverage.sizes[-1].exhaustive)
        self.assertEqual(coverage.exhaustive_up_to, 1)          # size 2 is not counted as checked

    def test_the_judge_never_says_wrong_or_correct_then(self):
        with mock.patch.object(models, "RECHECK_WORK", 1):
            verdict, message = judge("∃xCx", self.KEY)
            self.assertEqual(verdict, "unverified")
            self.assertNotIn("Correct", message)
            self.assertEqual(judge("∀y∀y∀yCy", self.KEY)[0], "correct")      # alpha-equal: no model needed
            self.assertEqual(judge("∀y∀xCx", self.KEY)[0], "correct")        # decided equivalent: no model
        self.assertEqual(judge("∃xCx", self.KEY)[0], "wrong")


# ------------------------------------------------------------------- the review's slow inputs

class ReviewedInputsAreFast(unittest.TestCase):
    KEY = {"id": "u5-d5-copy", "scheme": {"C1": "{1} is cute"}, "answer": "∀xCx"}

    def test_vacuous_universal_prefix(self):
        for n in (20, 22, 24, 98):
            for text, verdict in [("∀y" * n + "∃xCx", "wrong"), ("∃y" * n + "∃xCx", "wrong"),
                                  ("∀y" * n + "∀xCx", "correct"), ("∃y" * n + "∀xCx", "correct")]:
                start = time.perf_counter()
                got, message = judge(text, self.KEY)
                self.assertLess(time.perf_counter() - start, 1.0, (n, text))
                self.assertEqual(got, verdict, (n, text, message))
                if verdict == "wrong":
                    self.assertIn("UD: {", message)

    def test_non_monadic_prefix_is_never_slow_and_never_wrongly_decided(self):
        drill = {"id": "x", "scheme": {"L2": "{1} loves {2}"}, "answer": "∀x∀yL(xy)"}
        for n in (10, 40):
            start = time.perf_counter()
            verdict, _ = judge("∀z" * n + "∃x∀yL(xy)", drill)
            self.assertLess(time.perf_counter() - start, 1.0)
            self.assertIn(verdict, ("wrong", "unverified"))
            verdict, _ = judge("∀z" * n + "∀x∀yL(xy)", drill)
            self.assertIn(verdict, ("correct", "unverified"))      # equivalent: never wrong


# ---------------------------------------------------------------------- drill cache and limits

class DrillPreparation(unittest.TestCase):
    def setUp(self):
        practice._prepare_cached.cache_clear()

    def test_the_drill_is_parsed_once(self):
        drill = {"id": "cache-1", "scheme": {"F1": "{1} is a frog", "G1": "{1} is green"},
                 "answer": "∀x(Fx → Gx)", "alternatives": ["∼∃x(Fx ∧ ∼Gx)"]}
        real = practice.parse
        with mock.patch.object(practice, "parse", side_effect=real) as spy:
            judge("∀y(Fy → Gy)", drill)
            first = spy.call_count
            judge("∀z(Fz → Gz)", drill)
            judge("∃xFx", drill)
        self.assertEqual(first, 3)                                  # attempt, answer, one alternative
        self.assertEqual(spy.call_count, first + 1 + 1)             # then only each attempt

    def test_an_edited_drill_is_a_different_entry(self):
        drill = {"id": "cache-2", "scheme": {"F1": "{1} is a frog"}, "answer": "∃xFx"}
        self.assertEqual(judge("∃yFy", drill)[0], "correct")
        edited = {**drill, "answer": "∀xFx"}
        self.assertEqual(judge("∃yFy", edited)[0], "wrong")
        edited["alternatives"] = ["∼∃x∼Fx"]
        self.assertEqual(judge("∼∃y∼Fy", edited)[0], "correct")
        self.assertEqual(judge("∃yFy", drill)[0], "correct")

    def test_unusable_drills_are_errors_every_time(self):
        drill = {"id": "cache-3", "scheme": {"F1": "{1} is a frog"}, "answer": "∃xGx"}
        for _ in range(2):
            self.assertEqual(judge("∃xFx", drill)[0], "error")

    def test_at_most_twelve_alternatives(self):
        alts = ["∃x(Fx ∧ " + "∼" * (2 * i) + "Fx)" for i in range(MAX_ALTERNATIVES)]
        drill = {"id": "cache-4", "scheme": {"F1": "{1} is a frog"}, "answer": "∃xFx", "alternatives": alts}
        self.assertEqual(judge("∃xFx", drill)[0], "correct")
        too_many = {**drill, "alternatives": alts + ["∃x(Fx ∧ Fx ∧ Fx)"]}
        verdict, message = judge("∃xFx", too_many)
        self.assertEqual(verdict, "error")
        self.assertIn("stored", message)

    def test_the_reviewed_flood_of_alternatives_costs_nothing(self):
        alt = "∀x(" + "∧".join(["Cx"] * 65) + ")"
        drill = {"id": "cache-5", "scheme": {"C1": "{1} is cute"}, "answer": "∀xCx",
                 "alternatives": [alt] * 15_000}
        start = time.perf_counter()
        self.assertEqual(judge("∀xCx", drill)[0], "error")
        self.assertLess(time.perf_counter() - start, 0.5)

    def test_alternatives_must_be_text(self):
        for bad in ("∃xFx", [1], [["∃xFx"]]):
            drill = {"id": "cache-6", "scheme": {"F1": "{1} is a frog"}, "answer": "∃xFx",
                     "alternatives": bad}
            self.assertEqual(judge("∃xFx", drill)[0], "error", bad)


# ------------------------------------------------------- sentence-letters-only scheme (finding 6)

class SentenceOnlyScheme(unittest.TestCase):
    DRILL = {"id": "so-1", "english": "e", "scheme": {"P": "it rains"}, "answer": "∀xP"}

    def test_dispatch_treats_it_as_sentential(self):
        self.assertFalse(is_predicate_drill(self.DRILL))
        self.assertFalse(is_predicate_drill({"scheme": {"P": "p", "Q": "q"}, "answer": "P ∧ Q"}))
        self.assertTrue(is_predicate_drill({"scheme": {"P": "p", "a": "Alice"}, "answer": "P"}))

    def test_an_attempt_with_a_quantifier_is_an_error_with_a_clear_message(self):
        drill = {"id": "so-2", "english": "e", "scheme": {"P": "it rains", "Q": "it is cold"},
                 "answer": "P ∧ Q"}
        for text in ["∀xP", "∃x(P ∧ Q)", "Fa ∧ Q", "a=a ∧ P"]:
            verdict, message = judge_drill(text, drill)
            self.assertEqual(verdict, "error", text)
            self.assertIn("sentence letters and connectives only", message)
            self.assertIn("no predicate letters or names", message)
        self.assertEqual(judge_drill("Q ∧ P", drill)[0], "right")

    def test_the_validator_rejects_such_a_drill(self):
        vc.errors.clear()
        self.addCleanup(vc.errors.clear)
        import tempfile
        with tempfile.TemporaryDirectory() as folder:
            vc.check_unit(unit_file(folder, drills=[pdrill("∀xP", {"P": "it rains"})]), set(), None)
        self.assertTrue(any("a predicate drill needs a predicate letter or a name" in e
                            for e in vc.errors), vc.errors)
        # called on its own, the predicate check says the same
        vc.errors.clear()
        vc.check_predicate_drill("w", pdrill("∀xP", {"P": "it rains"}))
        self.assertTrue(any("needs a predicate letter or a name" in e for e in vc.errors), vc.errors)


# ----------------------------------------------------------- operation symbols and identity (job B)

SCHEME_OP = {"L2": "{1} likes {2}", "a1": "the cousin of {1}", "e": "Tom"}
COUSIN = {"id": "op-1", "english": "Tom's cousin likes Tom.", "scheme": SCHEME_OP, "answer": "L(a(e)e)"}
ONE = {"id": "id-1", "english": "Exactly one thing is F.", "scheme": {"F1": "{1} is F"},
       "answer": "∃x(Fx ∧ ∀y(Fy → y=x))", "alternatives": ["∃x∀y(Fy ↔ y=x)"]}


def genuine(text, drill):
    """find_difference between the attempt and the answer: a model, confirmed by the naive evaluator."""
    a, key = parse(text), parse(drill["answer"])
    found, _ = find_difference(a, key)
    assert found is not None, text
    m = found.model
    assert naive(a, m, {}) != naive(key, m, {})
    assert naive(a, m, {}) == found.a_true
    return found


class SchemeReading(unittest.TestCase):
    def test_operations_and_names(self):
        s = parse_scheme({**SCHEME_OP, "f0": "Jodie", "h2": "the sum of {1} and {2}", "P": "it rains"})
        self.assertEqual(s.ops, {"a": (1, "the cousin of {1}"), "h": (2, "the sum of {1} and {2}")})
        self.assertEqual(s.names, {"e": "Tom", "f": "Jodie"})            # f0 is the name f
        self.assertEqual(s.preds["L"], (2, "{1} likes {2}"))
        self.assertEqual(s.keys(), {"L", "a", "e", "f", "h", "P"})
        self.assertEqual(parse_scheme({"c3": "{3} is between {1} and {2}"}).ops["c"][0], 3)

    def test_rows_show_operations_after_names(self):
        rows = scheme_rows({"a1": "the cousin of {1}", "e": "Tom", "L2": "{1} likes {2}", "P": "it rains",
                            "f0": "Jodie"})
        self.assertEqual(rows, [("L", "{1} likes {2}"), ("P", "it rains"), ("e", "Tom"), ("f", "Jodie"),
                                ("a", "the cousin of {1}")])

    def test_bad_keys(self):
        for bad in [{"a1": "the cousin"}, {"a1": "{1} {2}"}, {"a2": "{1}"}, {"a1": "{2}"}, {"a4": "{1}"},
                    {"i1": "{1}"}, {"a": "Ann", "a1": "the cousin of {1}"},
                    {"a0": "Ann", "a": "Ann"}, {"a1": "the cousin of {1}", "a2": "{1} {2}"},
                    {"a1": " "}, {"A1": "{1}", "A2": "{1} {2}"}, {"a00": "x"}, {"aa": "x"}]:
            with self.assertRaises(ValueError, msg=bad):
                parse_scheme(bad)
        with self.assertRaises(ValueError) as cm:
            parse_scheme({"a": "Ann", "a1": "the cousin of {1}"})
        self.assertIn("a name or an operation symbol, not both", str(cm.exception))


class OperationChecks(unittest.TestCase):
    def problems(self, text):
        return scheme_problems(parse(text), parse_scheme(SCHEME_OP))

    def test_good(self):
        for text in ["L(a(e)e)", "L(a(a(e))e)", "∀xL(a(x)e)", "a(e)=e", "∀x(x=a(e) → L(xe))"]:
            self.assertEqual(self.problems(text), [], text)

    def test_wrong_number_of_terms(self):
        self.assertIn("In the scheme a takes one term (the cousin of {1}), but your sentence gives it two "
                      "terms", " ".join(self.problems("L(a(ee)e)")))
        scheme = parse_scheme({"h2": "the sum of {1} and {2}", "L2": "{1} likes {2}", "e": "Tom"})
        self.assertIn("In the scheme h takes two terms (the sum of {1} and {2}), but your sentence gives it "
                      "one term", " ".join(scheme_problems(parse("L(h(e)e)"), scheme)))
        self.assertEqual(scheme_problems(parse("L(h(ee)e)"), scheme), [])

    def test_a_name_used_as_an_operation_and_back(self):
        self.assertIn("e is a name in the scheme (Tom), so it cannot take terms in brackets",
                      " ".join(self.problems("∀xL(e(x)a(x))")))
        problems = " ".join(self.problems("L(ae)"))
        self.assertIn("a is an operation symbol in the scheme (the cousin of {1})", problems)
        self.assertIn("in brackets", problems)
        self.assertNotIn("a is not in the abbreviation scheme", problems)

    def test_unknown_operation(self):
        self.assertIn("b is not in the abbreviation scheme", " ".join(self.problems("L(b(e)e)")))

    def test_verdicts_for_each(self):
        for text, words in [("L(a(ee)e)", "In the scheme a takes one term"),
                            ("L(ae)", "a is an operation symbol"),
                            ("∀xL(e(x)a(x))", "e is a name in the scheme"),
                            ("L(b(e)e)", "b is not in the abbreviation scheme"),
                            ("L(a(x)e)", "x is free"),
                            ("L(a(e)e) ∧ a(e)=f", "f is not in the abbreviation scheme")]:
            verdict, message = judge(text, COUSIN)
            self.assertEqual(verdict, "error", text)
            self.assertIn(words, message, text)


class OperationVerdicts(unittest.TestCase):
    def test_correct_wrong_unverified(self):
        self.assertEqual(judge("L(a(e)e)", COUSIN), ("correct", "Correct."))
        self.assertEqual(judge("(L(a(e)e))"[1:-1], COUSIN)[0], "correct")
        for text in ["L(ea(e))", "L(a(a(e))e)", "L(a(e)a(e))", "∃xL(xe)", "∀xL(xe)", "L(ee)",
                     "∃x(x=a(e) ∧ L(ex))"]:
            verdict, message = judge(text, COUSIN)
            self.assertEqual(verdict, "wrong", text)
            self.assertIn("UD: {", message)
            self.assertIn("a: a(0)=", message)                           # the operation's table is shown
            genuine(text, COUSIN)
        for text in ["∃x(x=a(e) ∧ L(xe))", "∀x(x=a(e) → L(xe))", "∃x(x=a(e) ∧ ∃y(y=e ∧ L(xy)))"]:
            verdict, message = judge(text, COUSIN)
            self.assertEqual(verdict, "unverified", text)                # equivalent, not listed
            self.assertIn("NOT a proof", message)
            self.assertNotIn("Correct", message)

    def test_an_alternative_is_accepted_and_says_so(self):
        drill = {**COUSIN, "id": "op-2", "alternatives": ["∃x(x=a(e) ∧ L(xe))"]}
        verdict, message = judge("∃y(y=a(e) ∧ L(ye))", drill)
        self.assertEqual(verdict, "correct")
        self.assertIn("one of the accepted symbolizations", message)

    def test_a_name_beside_an_operation_in_the_same_sentence_is_an_error(self):
        verdict, message = judge("L(a(e)e) ∧ L(ae)", COUSIN)
        self.assertEqual(verdict, "error")
        self.assertIn("a is used both as a name and as an operation symbol", message)
        self.assertIn("never both", message)

    def test_two_operations_of_two_places_stay_in_time(self):
        drill = {"id": "op-3", "english": "e",
                 "scheme": {"L2": "{1} likes {2}", "F1": "{1} is F", "G1": "{1} is G", "h2": "sum {1} {2}",
                            "b2": "product {1} {2}", "a1": "cousin of {1}", "e": "Tom", "f": "Jodie",
                            "d": "Gus"},
                 "answer": "∀x∀y(Fx ∧ Gy → L(h(xy)b(a(e)y))) ∧ ∃z(L(zf) ∧ z=d)"}
        cases = [("∀x∀y(Fx ∧ Gy → L(h(xy)b(a(e)y))) ∧ ∃z(L(zf) ∧ z=d)", "correct"),
                 ("∀x∀y(Fx ∧ Gy → L(h(yx)b(a(e)y))) ∧ ∃z(L(zf) ∧ z=d)", "wrong"),
                 ("∀x∀y(Fx ∧ Gy → L(h(xy)b(a(e)y))) ∧ L(df)", "unverified"),       # equivalent
                 ("∀x∀y(Fx ∧ Gy → L(h(xy)b(a(f)y))) ∧ ∃z(L(zf) ∧ z=d)", "wrong"),
                 ("∀x∀y(Fx ∧ Gy → L(b(xy)h(a(e)y))) ∧ ∃z(L(zf) ∧ z=d)", "wrong"),
                 ("∀x∀y(Fx ∧ Gy → L(h(xy)b(a(e)y))) ∧ ∃z(L(zf) ∧ z=e)", "wrong")]
        for text, expected in cases:
            start = time.perf_counter()
            verdict, _ = judge(text, drill)
            self.assertLess(time.perf_counter() - start, 1.0, text)
            self.assertEqual(verdict, expected, text)
            if expected == "wrong":
                genuine(text, drill)


class IdentityVerdicts(unittest.TestCase):
    def test_exactly_one(self):
        self.assertEqual(judge("∃x(Fx ∧ ∀y(Fy → y=x))", ONE), ("correct", "Correct."))
        self.assertEqual(judge("∃z(Fz ∧ ∀w(Fw → w=z))", ONE)[0], "correct")
        verdict, message = judge("∃x∀y(Fy ↔ y=x)", ONE)               # the listed alternative
        self.assertEqual(verdict, "correct")
        self.assertIn("accepted", message)
        self.assertEqual(judge("∃w∀z(Fz ↔ z=w)", ONE)[0], "correct")   # alpha-equal to it
        for text in ["∃xFx", "∃x(Fx ∧ ∀y(Fy → y≠x))", "∀x∀y(Fx ∧ Fy → x=y)", "∃x∃y(Fx ∧ Fy ∧ x≠y)",
                     "∃x(Fx ∧ ∀y(Fy → y=x)) ∧ ∃x∼Fx", "∃x∀y(Fy → y=x)", "∃x∃y(x≠y ∧ ∀z(Fz → z=x ∨ z=y))"]:
            verdict, message = judge(text, ONE)
            self.assertEqual(verdict, "wrong", text)
            self.assertIn("UD: {", message)
            genuine(text, ONE)
        for text in ["∃x∀y(y=x ↔ Fy)", "∃x(Fx ∧ ∀y(y≠x → ∼Fy))"]:     # equivalent, not listed
            self.assertEqual(judge(text, ONE)[0], "unverified", text)

    def test_timing(self):
        for text in ["∃xFx", "∃x∀y(y=x ↔ Fy)", "∃x∀y(Fy ↔ y=x)", "∀x∀y(Fx ∧ Fy → x=y)"]:
            start = time.perf_counter()
            judge(text, ONE)
            self.assertLess(time.perf_counter() - start, 1.0, text)


# --------------------------------------------------------------------------- the validator

class ValidatorAlternatives(unittest.TestCase):
    def problems(self, *drills):
        vc.errors.clear()
        self.addCleanup(vc.errors.clear)
        import tempfile
        with tempfile.TemporaryDirectory() as folder:
            vc.check_unit(unit_file(folder, drills=drills), set(), None)
        return list(vc.errors)

    def assertProblem(self, words, *drills):
        errors = self.problems(*drills)
        self.assertTrue(any(words in e for e in errors), errors)

    def test_the_reviewed_unsound_alternative_is_rejected(self):
        # a≠a is always false; "there are at least three things other than a" is true in a model with
        # four members (a and three others) and false in every smaller one
        alt = "∃x∃y∃z(a≠x ∧ a≠y ∧ a≠z ∧ x≠y ∧ x≠z ∧ y≠z)"
        drill = pdrill("a≠a", {"a": "Alice"}, alternatives=[alt])
        self.assertProblem("is not equivalent to the answer", drill)
        self.assertProblem("UD: {0, 1, 2, 3}", drill)                  # the four-member model is shown
        found = find_difference(parse(alt), parse("a≠a"), max_size=3)[0]
        self.assertIsNone(found)                                       # the app's own search cannot see it
        self.assertIsNotNone(vc.hard_difference(parse(alt), parse("a≠a")))

    def test_a_difference_that_needs_five_members(self):
        five = "∃x∃y∃z∃w(" + " ∧ ".join(f"a≠{v}" for v in "xyzw") + " ∧ " + \
               " ∧ ".join(f"{p}≠{q}" for p, q in itertools.combinations("xyzw", 2)) + ")"
        self.assertProblem("is not equivalent", pdrill("a≠a", {"a": "Alice"}, alternatives=[five]))

    def test_good_identity_and_operation_drills(self):
        one = pdrill(ONE["answer"], ONE["scheme"], alternatives=ONE["alternatives"])
        op = pdrill("L(a(e)e)", SCHEME_OP, alternatives=["∃x(x=a(e) ∧ L(xe))"])
        with reviewed(one, op):                  # proved and marked by a reviewer (CONTENT_SCHEMA.md)
            self.assertEqual(self.problems(one), [])
            self.assertEqual(self.problems(op), [])

    def test_a_bad_operation_alternative_shows_its_table(self):
        self.assertProblem("a: a(0)=", pdrill("L(a(e)e)", SCHEME_OP, alternatives=["L(ea(e))"]))

    def test_operation_letters_must_be_used_and_fit(self):
        self.assertProblem("does not use the scheme letters ['a']", pdrill("L(ee)", SCHEME_OP))
        self.assertProblem("In the scheme a takes one term", pdrill("L(a(ee)e)", SCHEME_OP))
        self.assertProblem("a is an operation symbol in the scheme", pdrill("L(ae)", SCHEME_OP))
        self.assertProblem("bad scheme", pdrill("L(a(e)e)", {**SCHEME_OP, "a": "Ann"}))
        self.assertProblem("bad scheme", pdrill("L(a(e)e)", {**SCHEME_OP, "a1": "the cousin"}))

    def test_at_most_twelve_alternatives_and_no_repeats(self):
        scheme = {"F1": "{1} is F"}
        many = [f"∃x(Fx ∧ ∀y(Fy → y=x)) ∧ ∃x(Fx ∧ " + "∼" * (2 * i) + "Fx)" for i in range(13)]
        self.assertProblem("at most 12", pdrill(ONE["answer"], scheme, alternatives=many))
        twelve = pdrill(ONE["answer"], scheme, alternatives=many[:12])
        with reviewed(twelve):
            self.assertEqual(self.problems(twelve), [])
        self.assertProblem("is listed twice",
                           pdrill(ONE["answer"], scheme,
                                  alternatives=["∃x∀y(Fy ↔ y=x)", "∃z∀w(Fw ↔ w=z)"]))
        self.assertProblem("is the answer again",
                           pdrill(ONE["answer"], scheme, alternatives=["∃z(Fz ∧ ∀w(Fw → w=z))"]))
        # monadic drills too
        mono = pdrill("∀x(Fx → Gx)", {"F1": "f {1}", "G1": "g {1}"},
                      alternatives=["∼∃x(Fx ∧ ∼Gx)", "∼∃y(Fy ∧ ∼Gy)"])
        self.assertProblem("is listed twice", mono)

    def test_the_search_is_harder_than_grading(self):
        self.assertGreater(vc.HARD_SIZE, models.DEFAULT_MAX_SIZE)
        self.assertGreater(vc.HARD_BUDGET, models.DEFAULT_BUDGET)
        self.assertGreater(vc.HARD_WORK, models.DEFAULT_WORK)
        self.assertGreater(len(vc.HARD_SEEDS), 1)


if __name__ == "__main__":
    unittest.main()
