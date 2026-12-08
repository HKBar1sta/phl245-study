"""Parser tests. Each case names the source that fixes the expected result
(L = lecture transcript citation, B = Parsons textbook chapter/section)."""
import unittest

import random

from phl245.logic.syntax import (MAX_LENGTH, MAX_SYMBOLS, Atom, Bin, Eq, Name, Not, Op, ParseError,
                                 Pred, Quant, Var, classify, connective_occurrences, informal,
                                 main_connective, normalise, numbered_occurrences, official, parse,
                                 sentence_letters, show, subformulas, symbol_count)

P, Q, R, S = (Atom(x) for x in "PQRS")


class Informal(unittest.TestCase):
    def test_b_ch2_s1_conventions(self):
        # B ch2 §1 "Informal Conventions"
        self.assertEqual(parse("P∨Q → R"), parse("(P∨Q) → R"))
        self.assertEqual(parse("P ↔ Q∧R"), parse("P ↔ (Q∧R)"))
        self.assertEqual(parse("P∨Q∨R"), parse("(P∨Q) ∨ R"))
        self.assertEqual(parse("P∧Q∧R"), parse("(P∧Q) ∧ R"))
        self.assertEqual(parse("P∧Q → R"), Bin("→", Bin("∧", P, Q), R))
        self.assertEqual(parse("P ∧ (Q→R)"), Bin("∧", P, Bin("→", Q, R)))
        self.assertEqual(parse("(P↔Q) ∨ R"), Bin("∨", Bin("↔", P, Q), R))

    def test_rightmost_rule(self):
        # L [2iTh4IL1ahk 07:43]: in a run of ands the right-most is the main connective
        f = parse("P ∧ Q ∧ R ∧ S")
        self.assertEqual(f, Bin("∧", Bin("∧", Bin("∧", P, Q), R), S))

    def test_hierarchy(self):
        # L [2iTh4IL1ahk 11:34]: the arrow dominates ∨ and ∧; negation is weakest
        f = parse("∼(P ∧ Q) ↔ R ∨ (S ∧ P)")
        self.assertEqual(main_connective(f), "↔")
        self.assertEqual(parse("∼P ∧ Q"), Bin("∧", Not(P), Q))

    def test_max_bracket_removal(self):
        # L [2iTh4IL1ahk 06:37]: official (P ∨ (Q → (P ∧ R))) is informally P ∨ (Q → P ∧ R)
        f = parse("(P ∨ (Q → (P ∧ R)))")
        self.assertEqual(informal(f), "P ∨ (Q → P ∧ R)")
        self.assertEqual(parse(informal(f)), f)


class NotWellFormed(unittest.TestCase):
    def bad(self, text):
        with self.assertRaises(ParseError, msg=text):
            parse(text)

    def test_lecture_examples(self):
        # L [2iTh4IL1ahk 13:48-15:23]
        self.bad("∼(P)")                 # parentheses round an atomic sentence
        self.bad("(∼(P ∧ Q))")           # parentheses round a negation
        self.bad("X ∧ Y ∨ Z")            # mixture of ands and ors
        self.bad("S → T → V")            # right-most rule does not apply to arrows
        self.bad("((P → Q) → R")         # one more open than close

    def test_more(self):
        self.bad("P → Q ↔ R")            # no ranking between the arrows (rules_spec §2)
        self.bad("((P ∧ Q))")
        self.bad("P Q")
        self.bad("P ∧")
        self.bad("")
        self.bad("P)")
        self.bad("(P ∧ Q) ∨ R ∧ S")

    def test_predicate_lecture_examples(self):
        # L [k8h-dH5hkVw 05:01-13:54]
        self.bad("A")                    # bare predicate letter
        self.bad("Sa")                   # S is a sentence letter
        self.bad("c")                    # a term on its own
        self.bad("∃y(Gy)")               # parentheses round an atomic formula
        self.bad("∀aFa")                 # quantifier needs a variable
        self.bad("(∀xFx)")               # parentheses round a quantified formula
        self.bad("∼(x=y)")               # parentheses round an atomic formula
        self.bad("F(x)")                 # L [l1QX60Ij8IA 01:47]: never brackets on a one-place predicate
        self.bad("Lab")                  # L [l1QX60Ij8IA 01:47]: many-place terms go in brackets


class Classify(unittest.TestCase):
    def test_kinds(self):
        self.assertEqual(classify("(P ∨ Q)")[0], "official")
        self.assertEqual(classify("P ∨ Q")[0], "informal")
        self.assertEqual(classify("((S ∧ T) → (R ∧ Z))")[0], "official")
        self.assertEqual(classify("∼P")[0], "official")
        self.assertEqual(classify("P")[0], "official")
        self.assertEqual(classify("(P → Q) → R")[0], "informal")
        self.assertEqual(classify("P → Q → R")[0], "not well formed")
        self.assertEqual(classify("[P ∨ Q]")[0], "official")


class Printing(unittest.TestCase):
    def test_round_trip(self):
        for text in ["P", "∼∼P", "P ∧ Q ∧ R", "P ∧ (Q ∧ R)", "(P → Q) → R", "P → (Q → R)",
                     "P ∨ Q → R ∧ S", "∼(P ∨ Q) ↔ ∼P ∧ ∼Q", "(P ↔ Q) ∨ R", "P ∧ (Q ∨ R)",
                     "∀x(Fx → Gx)", "∃x(Fx ∧ ∼Gx)", "∀x∃yL(xy)", "∀xFx → Ga", "∼∀x∼Fx",
                     "∀x(Fx → ∃y(Gy ∧ L(xy)))", "Ff(a)", "L(a,f(x))", "a=b", "∼a=b",
                     "∃x∃y(∼x=y ∧ Fx ∧ Fy)"]:
            f = parse(text)
            self.assertEqual(parse(informal(f)), f, text)
            self.assertEqual(parse(official(f)), f, text)

    def test_official(self):
        self.assertEqual(official(parse("P ∧ Q → R")), "((P ∧ Q) → R)")

    def test_aliases(self):
        self.assertEqual(parse("~P & Q -> R | S"), parse("∼P ∧ Q → R ∨ S"))
        self.assertEqual(parse("P <-> Q"), parse("P ↔ Q"))
        self.assertEqual(parse("@x(Fx -> Gx)"), parse("∀x(Fx → Gx)"))
        self.assertEqual(parse("$xFx"), parse("∃xFx"))
        self.assertEqual(parse("a≠b"), Not(Eq(Name("a"), Name("b"))))


class Predicate(unittest.TestCase):
    def test_terms(self):
        self.assertEqual(parse("Fa"), Pred("F", (Name("a"),)))
        self.assertEqual(parse("L(ab)"), Pred("L", (Name("a"), Name("b"))))
        self.assertEqual(parse("L(a,x)"), Pred("L", (Name("a"), Var("x"))))
        self.assertEqual(parse("G(cxy)"), Pred("G", (Name("c"), Var("x"), Var("y"))))   # B ch4 §1
        self.assertEqual(parse("Fa(x)"), Pred("F", (Op("a", (Var("x"),)),)))

    def test_scope(self):
        # the quantifier takes only what is immediately to its right
        self.assertEqual(parse("∀xFx → Gx"),
                         Bin("→", Quant("∀", "x", Pred("F", (Var("x"),))), Pred("G", (Var("x"),))))
        # B ch3 §9 example
        f = parse("∀z(Dz ∧ Ez → ∃u(Du ∨ Fz))")
        self.assertEqual(main_connective(f), "∀")
        self.assertEqual(main_connective(f.sub), "→")


class Brackets(unittest.TestCase):
    """A closing bracket must match its opener: ( with ), [ with ], ‹ with › (decision for finding 1)."""

    def test_matching_kinds_are_allowed(self):
        self.assertEqual(parse("[P ∧ Q]"), parse("(P ∧ Q)"))
        self.assertEqual(parse("‹P ∧ Q›"), parse("(P ∧ Q)"))
        self.assertEqual(parse("[P ∧ (Q ∨ R)] → S"), parse("(P ∧ (Q ∨ R)) → S"))
        self.assertEqual(classify("[P ∨ Q]")[0], "official")
        self.assertEqual(normalise("[P ∨ Q]"), "(P ∨ Q)")
        self.assertEqual(parse("L[ab]"), parse("L(ab)"))
        self.assertEqual(parse("Ff[a]"), parse("Ff(a)"))

    def test_mismatches_are_errors(self):
        for text in ["[P ∧ Q)", "(P ∧ Q]", "‹P ∧ Q)", "(P ∧ Q›", "[∼R → T)", "(P ∧ [Q ∨ R)]",
                     "L[ab)", "L(ab]", "Ff[a)", "∀x(Fx → Gx]"]:
            with self.assertRaises(ParseError, msg=text) as cm:
                parse(text)
            self.assertEqual(classify(text)[0], "not well formed", text)
        with self.assertRaises(ParseError) as cm:
            parse("[P ∧ Q)")
        self.assertIn("'['", cm.exception.message)
        self.assertIn("']'", cm.exception.message)


class TermLists(unittest.TestCase):
    def test_comma_needs_a_following_term(self):
        for text in ["L(ab,)", "Fa(x,)", "L(a,,b)", "L(,ab)", "L(a,f(x,))"]:
            with self.assertRaises(ParseError, msg=text):
                parse(text)

    def test_commas_still_allowed_between_terms(self):
        self.assertEqual(parse("L(a,b)"), parse("L(ab)"))
        self.assertEqual(parse("L(a,f(x),y)"), parse("L(af(x)y)"))

    def test_printers_write_no_commas(self):
        f = parse("L(a,f(x))")
        self.assertEqual(official(f), "L(af(x))")
        self.assertEqual(informal(f), "L(af(x))")
        self.assertEqual(str(Op("f", (Name("a"), Var("x")))), "f(ax)")
        self.assertEqual(parse(official(f)), f)
        g = parse("G(f(x,y),a,h(b))")
        self.assertNotIn(",", official(g))
        self.assertEqual(parse(official(g)), g)


class Limits(unittest.TestCase):
    """No input within the limits may raise RecursionError; longer input is a ParseError. The raw
    ceiling is MAX_LENGTH characters; the structural limit is MAX_SYMBOLS characters that are not
    spaces, brackets or commas."""

    def exercise(self, text):
        f = parse(text)
        official(f)
        informal(f)
        list(subformulas(f))
        sentence_letters(f)
        connective_occurrences(f)
        classify(text)
        return f

    def test_length_limit(self):
        self.assertEqual((MAX_LENGTH, MAX_SYMBOLS), (4000, 200))
        with self.assertRaises(ParseError) as cm:                  # the raw ceiling
            parse(" " * 4001 + "P")
        self.assertIn("4000", cm.exception.message)
        with self.assertRaises(ParseError) as cm:
            parse("P" + " " * 4000)
        self.assertIn("4000", cm.exception.message)
        parse("P" + " " * 3999)                    # exactly 4000 characters
        with self.assertRaises(ParseError) as cm:                  # the structural limit
            parse("∼" * 200 + "R")                 # 201 symbols
        self.assertIn("200", cm.exception.message)
        with self.assertRaises(ParseError):
            parse("∼" * 1500 + "R")
        parse("∼" * 199 + "R")                     # exactly 200 symbols

    def test_symbols_are_counted_without_spaces_brackets_and_commas(self):
        self.assertEqual(symbol_count("( P  ∧ [Q] ) , ‹R›"), 4)
        self.assertEqual(symbol_count("a≠b"), 4)               # prints as ∼a=b
        self.assertEqual(symbol_count("P <-> Q"), 5)
        padded = "(" * 1000 + "P" + ")" * 1000                 # brackets alone never reach the limit
        with self.assertRaises(ParseError) as cm:
            parse(padded)
        self.assertNotIn("symbols", cm.exception.message)
        spaced = " ".join(["R"] + ["∧ R"] * 99)                # 199 symbols, 397 characters
        parse(spaced)
        with self.assertRaises(ParseError) as cm:              # 201 symbols: too many
            parse(spaced + " ∧ R")
        self.assertIn("200", cm.exception.message)

    def test_199_negations_and_the_boundary(self):
        with self.assertRaises(ParseError):                        # 199 negations of nothing
            parse("∼" * 199)
        f = self.exercise("∼" * 199 + "R")                         # 200 symbols
        self.assertEqual(len(official(f)), 200)
        with self.assertRaises(ParseError):
            parse("∼" * 200 + "R")

    def test_deep_chains_within_the_limit(self):
        from phl245.logic import semantics as sem
        f = self.exercise("∼" * 198 + "R")
        self.assertEqual(sem.evaluate(f, {"R": True}), True)       # an even number of negations
        self.assertEqual(sem.evaluate(parse("∼" * 199 + "R"), {"R": True}), False)
        chain = " ∧ ".join(["R"] * 100)
        f = self.exercise(chain)
        self.assertEqual(sem.evaluate(f, {"R": True}), True)
        tight = "∧".join(["R"] * 100)              # 199 symbols, 99 nested conjunctions
        f = self.exercise(tight)
        self.assertEqual(sem.evaluate(f, {"R": False}), False)
        self.assertEqual(len(connective_occurrences(f)), 99)

    def test_deep_brackets_and_quantifiers(self):
        self.exercise("(P ∧ " * 60 + "P" + ")" * 60)
        self.exercise("∀x" * 99 + "Fx")
        self.exercise("∼(P ∧ " * 40 + "P" + ")" * 40)

    def test_printer_output_parses_back_at_the_limit(self):
        # round 2, issue 2: parse("P&" * 100 + "P") was accepted yet its printing was not
        with self.assertRaises(ParseError):
            parse("P&" * 100 + "P")                # 201 symbols
        worst = ["P&" * 99 + "P",                  # 199 symbols; official adds four characters a connective
                 "P&" * 98 + "P &" + "Q",
                 "(" + "P&" * 98 + "P)->Q",
                 "∼" * 199 + "P",
                 "∼" * 100 + "P ∧ " + "∼" * 94 + "P",
                 "∀x" * 99 + "Fx",
                 " ∨ ".join(["a≠b"] * 40),          # ≠ prints as ∼ and =: one more symbol each
                 " ∧ ".join(["a!=b"] * 40),
                 "P <-> Q",
                 "F" + "a(" * 99 + "x" + ")" * 99,   # operation terms: brackets are not counted
                 "L(" + "a(b)" * 49 + ")"]
        for text in worst:
            f = parse(text)
            for printed in (official(f), informal(f)):
                self.assertLessEqual(len(printed), MAX_LENGTH, text[:30])
                self.assertLessEqual(symbol_count(printed), MAX_SYMBOLS, text[:30])
                self.assertEqual(parse(printed), f, text[:30])
        self.assertGreater(len(official(parse(worst[0]))), 400)

    def test_printer_output_parses_back_for_random_formulas_at_the_limit(self):
        rng = random.Random(245)
        letters, ops = "PQRSTUVWXYZ", ["∧", "&", "∨", "|", "→", "->", "↔", "<->"]

        def build(budget):
            if budget < 3 or rng.random() < 0.2:
                return rng.choice([rng.choice(letters), rng.choice(letters),
                                   "a≠b", "a!=b", "Fa", "L(ab)", "Ff(a,x)"])
            if rng.random() < 0.2:
                inner = build(budget - 2)
                if inner.startswith("("):              # a bracketed binary formula, or a bare unit
                    pass
                elif len(inner) > 1 and inner[0] in letters and inner[1] in " ∧∨→↔&|-<":
                    inner = "(" + inner + ")"
                return rng.choice(["∼", "~", "∀x", "∃y"]) + inner
            half = (budget - 1) // 2
            return f"({build(half)} {rng.choice(ops)} {build(half)})"

        checked = 0
        for _ in range(1500):
            text = build(rng.choice([30, 100, 200, 260]))
            try:
                f = parse(text)
            except ParseError:
                continue
            checked += 1
            for printed in (official(f), informal(f)):
                self.assertEqual(parse(printed), f, text)
        self.assertGreater(checked, 500)


class Occurrences(unittest.TestCase):
    def test_innermost_first_left_to_right(self):
        f = parse("(P ∧ Q) ↔ (P ∧ Q)")
        occ = connective_occurrences(f)
        self.assertEqual(len(occ), 3)
        self.assertEqual(occ, [parse("P ∧ Q"), parse("P ∧ Q"), f])
        self.assertEqual(connective_occurrences(parse("∼(P ∨ ∼Q)")),
                         [parse("∼Q"), parse("P ∨ ∼Q"), parse("∼(P ∨ ∼Q)")])
        self.assertEqual(connective_occurrences(parse("P")), [])
        self.assertEqual(len(list(subformulas(f))), 4)             # distinct parts: P, Q, P∧Q, whole

    def test_left_to_right_place_in_the_displayed_sentence(self):
        f = parse("(P ∧ Q) ↔ (P ∧ Q)")                           # displayed: ∧ ↔ ∧
        self.assertEqual([(o.formula, o.index) for o in numbered_occurrences(f)],
                         [(parse("P ∧ Q"), 1), (parse("P ∧ Q"), 3), (f, 2)])
        g = parse("∼(P ∨ ∼Q)")                                  # displayed: ∼ ∨ ∼
        self.assertEqual([o.index for o in numbered_occurrences(g)], [3, 2, 1])
        self.assertEqual(numbered_occurrences(parse("P")), [])
        h = parse("∀x(Fx → ∃y∼Gy)")                              # ∀ → ∃ ∼
        self.assertEqual([(main_connective(o.formula), o.index) for o in numbered_occurrences(h)],
                         [("∼", 4), ("∃", 3), ("→", 2), ("∀", 1)])

    def test_places_match_the_printed_symbols(self):
        symbols = "∼∧∨→↔∀∃"
        for text in ["P ∧ Q ∧ R", "∼(P ∨ ∼Q) ↔ ∼P ∧ ∼Q", "(P → Q) → (R ↔ (S ∨ ∼T))",
                     "P → (Q → (R → S))", "∼∼(P ∧ Q) ∨ R", "∀x(Fx → Gx) ∧ ∃y∼Hy"]:
            f = parse(text)
            printed = [ch for ch in show(f) if ch in symbols]
            occurrences = numbered_occurrences(f)
            self.assertEqual(sorted(o.index for o in occurrences), list(range(1, len(printed) + 1)), text)
            for o in occurrences:
                self.assertEqual(printed[o.index - 1], main_connective(o.formula), text)
            self.assertEqual([o.formula for o in occurrences], connective_occurrences(f))

    def test_very_deep_formula_needs_no_recursion(self):
        f = parse("∼" * 199 + "P")
        self.assertEqual([o.index for o in numbered_occurrences(f)], list(range(199, 0, -1)))


if __name__ == "__main__":
    unittest.main()
