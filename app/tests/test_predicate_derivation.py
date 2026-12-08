"""Targeted tests of the quantifier rules (Units 6 and 8; rules_spec §6, §6a; phl245/logic/quantifier.py).

Each classic fallacy is written as the derivation a student might try. The test asserts that the
checker rejects the offending line (with the reason) and never reports the derivation complete, and,
where the argument is invalid, that the model search really finds a countermodel (so the test is about
an invalid argument, not a quirk of notation). The slide examples (Good/Bad UI, Good/Bad EG, the UI and
EG lessons) are checked against the lecturer's marks.
"""

import unittest

from phl245.logic import quantifier as qr
from phl245.logic.derivation import Options, check, read_justification
from phl245.logic.syntax import Name, Op, Quant, Var, parse
from tests.predicate_oracle import countermodel


def run(premises, conclusion, lines, **opt):
    opt.setdefault("rules", "all")
    return check([parse(p) for p in premises], parse(conclusion), lines, Options(**opt))


def bad(rep):
    return [(r.number, r.message) for r in rep.lines if not r.ok]


class Oracle(unittest.TestCase):
    def test_oracle_finds_countermodels_and_respects_validity(self):
        p = parse
        self.assertIsNotNone(countermodel([p("∃xFx")], p("∀xFx")))
        self.assertIsNotNone(countermodel([p("∀x∃yL(xy)")], p("∃y∀xL(xy)")))
        self.assertIsNone(countermodel([p("∃x∀yL(xy)")], p("∀y∃xL(xy)")))
        self.assertIsNone(countermodel([p("∀xFx")], p("Fa")))
        self.assertIsNone(countermodel([], p("∀xFx→Fb")))
        # free variables: every assignment (Fx does not give ∀xFx; it does give Fx)
        self.assertIsNotNone(countermodel([p("Fx")], p("∀xFx")))
        self.assertIsNone(countermodel([p("Fx")], p("∃yFy")))


class Fallacies(unittest.TestCase):
    def rejects(self, premises, conclusion, lines, line, words, invalid=True, **opt):
        rep = run(premises, conclusion, lines, **opt)
        self.assertFalse(rep.complete, lines)
        msgs = dict(bad(rep))
        self.assertIn(line, msgs, (lines, bad(rep)))
        for w in words:
            self.assertIn(w, msgs[line])
        if invalid:
            self.assertIsNotNone(countermodel([parse(x) for x in premises], parse(conclusion)), premises)
        return rep

    # ---------------------------------------------------------------- EI
    def test_ei_to_a_variable_of_a_show_line_logic2010_message(self):
        # Logic 2010 Deriv 3.010 (F OROAXl9ND00 f_014): "x is not a new variable"
        self.rejects(["∀x(Fx ↔ P)", "∃xFx"], "∀xFx",
                     [("Show ∀xFx", ""), ("Show Fx", ""), ("Fx", "pr2 ei")], 3,
                     ["x is not a new variable"], invalid=False)

    def test_ei_then_ud_on_the_instantiated_variable(self):
        self.rejects(["∃xFx"], "∀xFx",
                     [("Show ∀xFx", ""), ("Show Fx", ""), ("Fx", "pr1 ei"), ("", "3 dd"), ("", "2 ud")],
                     3, ["not a new variable"])
        # EI first, then a UD on that letter: the UD restriction catches it
        self.rejects(["∃zFz"], "∀yFy",
                     [("Show ∀yFy", ""), ("Fi", "pr1 ei"), ("Show ∀iFi", ""), ("Show Fi", ""),
                      ("Fi", "2 r dd"), ("", "4 ud"), ("∀yFy", "3 av dd")],
                     6, ["ud restriction", "line 2"])

    def test_ei_to_a_variable_already_used_on_an_earlier_line(self):
        self.rejects(["∃xFx", "∃xGx"], "∃x(Fx∧Gx)",
                     [("Show ∃x(Fx∧Gx)", ""), ("Fi", "pr1 ei"), ("Gi", "pr2 ei"), ("Fi∧Gi", "2 3 adj"),
                      ("∃x(Fx∧Gx)", "4 eg dd")], 3, ["i is not a new variable", "line 2"])

    def test_ei_to_a_letter_bound_in_a_premise_or_the_conclusion(self):
        # HEdbcNPX4Aw: "i already occurs in the proof" (premise ∃i∼Ai), so the lecturer uses j
        self.rejects(["∃i∼Ai"], "∃x∼Ax", [("Show ∃x∼Ax", ""), ("∼Ai", "pr1 ei")], 2,
                     ["not a new variable", "premise 1"], invalid=False)
        self.rejects(["∃xFx"], "∃yFy", [("Show ∃yFy", ""), ("Fy", "pr1 ei")], 2,
                     ["not a new variable"], invalid=False)

    def test_ei_to_a_variable_of_a_boxed_line(self):
        lines = [("Show Q→∃xFx", ""), ("Q", "acd"), ("Show ∃xFx", ""), ("Show Gi→Gi", ""), ("Gi", "acd"),
                 ("", "5 cd"), ("Fi", "pr1 ei"), ("∃xFx", "7 eg dd"), ("", "3 cd")]
        rep = run(["∃xFx"], "Q→∃xFx", lines)
        self.assertIn(7, dict(bad(rep)))
        self.assertIn("not a new variable", dict(bad(rep))[7])

    def test_ei_to_a_name_or_an_operation_term(self):
        self.rejects(["∃xFx"], "Fa", [("Show Fa", ""), ("Fa", "pr1 ei"), ("", "2 dd")], 2,
                     ["must instantiate to a variable", "the name a"])
        self.rejects(["∃xFx"], "Ff(a)", [("Show Ff(a)", ""), ("Ff(a)", "pr1 ei")], 2,
                     ["operation term f(a)"])
        self.rejects(["∃xFx"], "Fa", [("Show Fa", ""), ("Fa", "pr1 ei/a")], 2,
                     ["must instantiate to a variable"])

    def test_ei_stands_alone(self):
        self.rejects(["∃xFx", "∃xGx"], "∃x(Fx∧Gx)",
                     [("Show ∃x(Fx∧Gx)", ""), ("Fi∧Gi", "pr1 pr2 ei ei adj")], 2, ["stands alone"])
        self.rejects(["∃xFx"], "Fi", [("Show Fi", ""), ("Fi", "pr1 ei dd")], 2, ["stands alone"],
                     invalid=False)
        self.rejects(["∃x∼∼Fx"], "∃xFx", [("Show ∃xFx", ""), ("Fi", "pr1 ei dn")], 2, ["stands alone"],
                     invalid=False)
        rep = run(["∃xFx"], "∃xFx", [("Show ∃xFx", ""), ("", "pr1 ei eg dd")])
        self.assertFalse(rep.complete)

    def test_ei_not_main_operator(self):
        self.rejects(["∃xFx→P"], "Fi→P", [("Show Fi→P", ""), ("Fi→P", "pr1 ei")], 2,
                     ["main operator"], invalid=False)

    # ---------------------------------------------------------------- UD
    def test_ud_on_a_variable_free_in_an_assumption(self):
        lines = [("Show ∀x(Fx→∀xFx)", ""), ("Show Fx→∀xFx", ""), ("Fx", "acd"), ("Show ∀xFx", ""),
                 ("Show Fx", ""), ("Fx", "3 r dd"), ("", "5 ud"), ("", "4 cd"), ("", "2 ud")]
        self.rejects([], "∀x(Fx→∀xFx)", lines, 7, ["ud restriction", "line 3"])

    def test_ud_on_a_variable_free_in_a_premise(self):
        self.rejects(["Fx"], "∀xFx", [("Show ∀xFx", ""), ("Show Fx", ""), ("Fx", "pr1 dd"), ("", "2 ud")],
                     4, ["ud restriction", "premise 1"])

    def test_ud_on_a_variable_free_in_an_available_derived_line(self):
        lines = [("Show ∀yFy", ""), ("Fx", "pr1 ei"), ("Show ∀xFx", ""), ("Show Fx", ""), ("Fx", "2 r dd"),
                 ("", "4 ud"), ("∀yFy", "3 av dd")]
        self.rejects(["∃zFz"], "∀yFy", lines, 6, ["ud restriction", "line 2"])

    def test_ud_must_keep_the_same_variable(self):
        self.rejects(["∀xFx"], "∀xFx", [("Show ∀xFx", ""), ("Show Fy", ""), ("Fy", "pr1 ui dd"),
                                         ("", "2 ud")], 4, ["same variable"], invalid=False)

    def test_ud_shape_and_place(self):
        # ud only for a ∀ show line; the completing line lies under it; one ud per line
        self.rejects(["∀xFx"], "∃xFx", [("Show ∃xFx", ""), ("Fx", "pr1 ui"), ("", "2 ud")], 3, ["∀"],
                     invalid=False)
        self.rejects(["∀xFx"], "∀xFx", [("Show ∀xFx", ""), ("", "pr1 ud")], 2, ["pr1 r ud"],
                     invalid=False)
        rep = run(["∀x∀yL(xy)"], "∀x∀yL(xy)", [("Show ∀x∀yL(xy)", ""), ("Show L(xy)", ""),
                                                 ("L(xy)", "pr1 ui ui dd"), ("", "2 ud ud")])
        self.assertIn("one ud closes one show line", dict(bad(rep))[4])
        self.assertFalse(rep.complete)

    def test_swap_of_quantifiers_never_completes(self):
        prem, conc = ["∀x∃yL(xy)"], "∃y∀xL(xy)"
        attempts = [
            # EI first, then UD on x: x is free in lines 2 and 3
            ([("Show ∃y∀xL(xy)", ""), ("∃yL(xy)", "pr1 ui"), ("L(xi)", "2 ei"), ("Show ∀xL(xi)", ""),
              ("Show L(xi)", ""), ("L(xi)", "3 r dd"), ("", "5 ud"), ("∃y∀xL(xy)", "4 eg dd")], 7),
            # the UD box first, then EI to the letter the show line uses
            ([("Show ∃y∀xL(xy)", ""), ("Show ∀xL(xi)", ""), ("Show L(xi)", ""), ("∃yL(xy)", "pr1 ui"),
              ("L(xi)", "4 ei dd"), ("", "3 ud"), ("∃y∀xL(xy)", "2 eg dd")], 5),
            ([("Show ∃y∀xL(xy)", ""), ("Show ∀xL(xi)", ""), ("Show L(xi)", ""), ("∃yL(xy)", "pr1 ui"),
              ("L(xi)", "4 ei"), ("", "5 dd"), ("", "3 ud"), ("∃y∀xL(xy)", "2 eg dd")], 5),
            # EG straight from an instance with x free
            ([("Show ∃y∀xL(xy)", ""), ("∃yL(xy)", "pr1 ui"), ("L(xi)", "2 ei"), ("∀xL(xi)", "3 ui"),
              ("∃y∀xL(xy)", "4 eg dd")], 4),
        ]
        self.assertIsNotNone(countermodel([parse(prem[0])], parse(conc)))
        for lines, line in attempts:
            with self.subTest(lines=lines):
                rep = run(prem, conc, lines)
                self.assertFalse(rep.complete)
                self.assertIn(line, dict(bad(rep)))

    def test_the_valid_direction_completes(self):
        lines = [("Show ∀y∃xL(xy)", ""), ("Show ∃xL(xy)", ""), ("∀yL(iy)", "pr1 ei"), ("L(iy)", "3 ui"),
                 ("∃xL(xy)", "4 eg dd"), ("", "2 ud")]
        rep = run(["∃x∀yL(xy)"], "∀y∃xL(xy)", lines)
        self.assertTrue(rep.complete, bad(rep))

    # ---------------------------------------------------------------- UI
    def test_ui_with_capture(self):
        self.rejects(["∀x∃yL(xy)"], "∃yL(yy)", [("Show ∃yL(yy)", ""), ("∃yL(yy)", "pr1 ui dd")], 2,
                     ["bound variable"])
        self.rejects(["∀x∃yL(xy)"], "∃yL(yy)", [("Show ∃yL(yy)", ""), ("∃yL(yy)", "pr1 ui/y dd")], 2,
                     ["bound variable"])
        # E1weRMzM08I UI lesson: the crossed-out instance to y
        self.rejects(["∀x∃yF(xa(x)y)"], "∃yF(ya(y)y)",
                     [("Show ∃yF(ya(y)y)", ""), ("∃yF(ya(y)y)", "pr1 ui")], 2, ["bound variable"])

    def test_ui_puts_one_term_everywhere(self):
        self.rejects(["∀xL(xx)"], "L(ab)", [("Show L(ab)", ""), ("L(ab)", "pr1 ui dd")], 2,
                     ["one and the same term"])
        self.rejects(["∀xL(xx)"], "L(ab)", [("Show L(ab)", ""), ("L(ab)", "pr1 ui/a dd")], 2,
                     ["ui to a gives L(aa)"])

    def test_ui_inside_a_subformula(self):
        self.rejects(["∀xFx→P"], "Fa→P", [("Show Fa→P", ""), ("Fa→P", "pr1 ui dd")], 2,
                     ["main operator"])
        self.rejects(["∼∀xFx"], "∼Fa", [("Show ∼Fa", ""), ("∼Fa", "pr1 ui dd")], 2, ["main operator"])
        self.rejects(["P∧∀xFx"], "P∧Fa", [("Show P∧Fa", ""), ("P∧Fa", "pr1 ui")], 2, ["main operator"],
                     invalid=False)

    # ---------------------------------------------------------------- EG
    def test_eg_with_capture(self):
        self.rejects(["∀yL(yy)"], "∃x∀yL(xy)", [("Show ∃x∀yL(xy)", ""), ("∃x∀yL(xy)", "pr1 eg dd")], 2,
                     ["captured"])

    def test_eg_replacing_different_terms(self):
        self.rejects(["L(ab)"], "∃xL(xx)", [("Show ∃xL(xx)", ""), ("∃xL(xx)", "pr1 eg dd")], 2,
                     ["ONE term"])
        # E1weRMzM08I (spoken bad example): a(i) in one place and a(a(i)) in another
        self.rejects(["F(a(i)b(i)a(a(i)))"], "∃xF(xb(i)x)",
                     [("Show ∃xF(xb(i)x)", ""), ("∃xF(xb(i)x)", "pr1 eg dd")], 2, ["ONE term"])

    def test_eg_restrictions_of_the_slide(self):
        # F 2uF6WwyuT9g S13, both bad examples
        self.rejects(["Fa∧∀x(Ha→Gx)"], "∃x(Fx∧∀x(Hx→Gx))",
                     [("Show ∃x(Fx∧∀x(Hx→Gx))", ""), ("∃x(Fx∧∀x(Hx→Gx))", "pr1 eg dd")], 2,
                     ["restriction 1"])
        self.rejects(["∀x∀y(Fx∧Gy)"], "∃y(Fy∧Gy)",
                     [("Show ∃y(Fy∧Gy)", ""), ("Fx∧Gy", "pr1 ui ui"), ("∃y(Fy∧Gy)", "2 eg dd")], 3,
                     ["restriction 2"], invalid=False)

    def test_eg_inside_a_subformula(self):
        self.rejects(["P→Fa"], "P→∃xFx", [("Show P→∃xFx", ""), ("P→∃xFx", "pr1 eg dd")], 2, ["∃"],
                     invalid=False)

    # ---------------------------------------------------------------- QN and AV
    def test_qn_misuse(self):
        self.rejects(["∼∀xFx"], "∀x∼Fx", [("Show ∀x∼Fx", ""), ("∀x∼Fx", "pr1 qn dd")], 2, ["qn"])
        self.rejects(["∼∀xFx∧P"], "∃x∼Fx∧P", [("Show ∃x∼Fx∧P", ""), ("∃x∼Fx∧P", "pr1 qn dd")], 2,
                     ["qn"], invalid=False)
        # the double negation lumped in: "that's cheating" (L0YtcJTSngk 18:56)
        rep = self.rejects(["∼∃x∼Fx"], "∀xFx", [("Show ∀xFx", ""), ("∀xFx", "pr1 qn dd")], 2,
                           ["cheating"], invalid=False)
        self.assertFalse(rep.complete)
        self.assertTrue(run(["∼∃x∼Fx"], "∀xFx", [("Show ∀xFx", ""), ("∀xFx", "pr1 qn dd")],
                            qn_textbook=True).complete)
        # the four literal forms
        for src, out in [("∼∀xFx", "∃x∼Fx"), ("∃x∼Fx", "∼∀xFx"), ("∼∃xFx", "∀x∼Fx"), ("∀x∼Fx", "∼∃xFx")]:
            self.assertTrue(run([src], out, [("Show " + out, ""), (out, "pr1 qn dd")]).complete, src)

    def test_av_with_a_clashing_variable(self):
        self.rejects(["∀x∃yL(xy)"], "∀y∃yL(yy)", [("Show ∀y∃yL(yy)", ""), ("∀y∃yL(yy)", "pr1 av dd")], 2,
                     ["cannot appear free or bound"])
        self.rejects(["∀xL(xa)"], "∀yL(ya)", [("Show ∀yL(ya)", ""), ("∀yL(xa)", "pr1 av")], 2, ["put for x"],
                     invalid=False)
        self.assertTrue(run(["∀xL(xa)"], "∀yL(ya)", [("Show ∀yL(ya)", ""), ("∀yL(ya)", "pr1 av dd")]).complete)

    def test_derived_rules_need_all_rules(self):
        rep = run(["∼∀xFx"], "∃x∼Fx", [("Show ∃x∼Fx", ""), ("∃x∼Fx", "pr1 qn dd")], rules="basic")
        self.assertIn("derived rule", dict(bad(rep))[2])
        rep = run(["∀xFx"], "∀yFy", [("Show ∀yFy", ""), ("∀yFy", "pr1 av dd")], rules="basic")
        self.assertIn("derived rule", dict(bad(rep))[2])
        rep = run(["∀xFx"], "Fa", [("Show Fa", ""), ("Fa", "pr1 ui dd")], rules="basic")
        self.assertTrue(rep.complete)


class SlideExamples(unittest.TestCase):
    """The lecturer's one-step examples, with the marks on the slides (F 2uF6WwyuT9g S3-S5, S12-S13;
    F E1weRMzM08I pages 1-2)."""

    def step(self, src, out, just):
        rep = run([src], "P", [("Show P", ""), (out, just)])
        return rep.lines[1].ok, rep.lines[1].message

    def test_good_and_bad_ui(self):
        a, b = "∀x(Fx→Gx)", "∀x(Fx→∃y(Gx∧Hy↔∼Fy∨Hx))"
        good = [(a, "Fx→Gx", "Pr1 UI"), (a, "Fy→Gy", "Pr1 UI"), (a, "Fa→Ga", "Pr1 UI/a"),
                (b, "Fz→∃y(Gz∧Hy↔∼Fy∨Hz)", "Pr1 UI"), (b, "Fb→∃y(Gb∧Hy↔∼Fy∨Hb)", "Pr1 UI/b"),
                ("∀x(Fx→∃y(Hx∧Gy))", "Fa→∃y(Ha∧Gy)", "pr1 ui"),
                ("∀x∃yF(xa(x)y)", "∃yF(da(d)y)", "pr1 ui"), ("∀x∃yF(xa(x)y)", "∃yF(a(b)a(a(b))y)", "pr1 ui"),
                ("∀x∃yF(xa(x)y)", "∃yF(d(ae(f)g)a(d(ae(f)g))y)", "pr1 ui")]
        bad_ = [(a, "Fy→Gx", "Pr1 UI"), (a, "Fx→Ga", "Pr1 UI/a"), (b, "Fz→∃y(Gz∧Hy↔∼Fy∨Hx)", "Pr1 UI"),
                (b, "Fb→∃y(Gb∧Hb↔∼Fy∨Hb)", "Pr1 UI/b"), (b, "Fy→∃y(Gy∧Hy↔∼Fy∨Hy)", "Pr1 UI/y"),
                ("∀x(Fx→∃y(Hx∧Gy))", "Fy→∃y(Hy∧Gy)", "pr1 ui"), ("∀x∃yF(xa(x)y)", "∃yF(ya(y)y)", "pr1 ui")]
        for src, out, just in good:
            self.assertEqual(self.step(src, out, just), (True, ""), (src, out))
        for src, out, just in bad_:
            self.assertFalse(self.step(src, out, just)[0], (src, out))

    def test_good_and_bad_eg(self):
        good = [("Fa∧Ga", "∃x(Fx∧Gx)"), ("Fa∧Ga", "∃y(Fy∧Gy)"), ("Fa∧Ga", "∃x(Fx∧Ga)"), ("Fa∧Ga", "∃z(Fa∧Gz)"),
                ("Fa∧Ga", "∃x(Fa∧Ga)"),
                ("F(a(i)b(i)a(a(i)))", "∃xF(a(x)b(x)a(a(x)))"), ("F(a(i)b(i)a(a(i)))", "∃xF(a(x)b(i)a(a(i)))"),
                ("F(a(i)b(i)a(a(i)))", "∃yF(yb(i)a(y))"), ("F(a(i)b(i)a(a(i)))", "∃zF(a(i)za(a(i)))")]
        bad_ = [("Fa∧∀x(Ha→Gx)", "∃x(Fx∧∀x(Hx→Gx))"), ("Fx∧Gy", "∃y(Fy∧Gy)")]
        for src, out in good:
            self.assertEqual(self.step(src, out, "pr1 eg"), (True, ""), (src, out))
        for src, out in bad_:
            self.assertFalse(self.step(src, out, "pr1 eg")[0], (src, out))


class Forms(unittest.TestCase):
    def test_justification_forms_of_the_boards(self):
        steps = read_justification("pr2 ui/b(a(i))", quantifiers=True)
        self.assertEqual(steps[0].rule, "ui")
        self.assertEqual(steps[0].side, ("term", Op("b", (Op("a", (Var("i"),)),))))
        self.assertEqual(read_justification("Pr1 UI/a", quantifiers=True)[0].side, ("term", Name("a")))
        self.assertEqual([s.rule for s in read_justification("Pr 3 UI UI", quantifiers=True)], ["ui", "ui"])
        self.assertEqual(read_justification("6 UD", quantifiers=True)[-1].rule, "ud")
        for text in ["pr1 ui/A", "pr1 mp/a", "pr1 /a ui", "pr1 ui/"]:
            with self.subTest(text):
                rep = run(["∀xFx"], "Fa", [("Show Fa", ""), ("Fa", text)])
                self.assertFalse(rep.lines[1].ok)

    def test_combined_lines(self):
        rep = run(["∀x∼∼Fx"], "Fa", [("Show Fa", ""), ("Fa", "pr1 ui dn dd")])
        self.assertTrue(rep.complete, bad(rep))
        rep = run(["∀x(Fx→Gx)", "Fa"], "∃xGx", [("Show ∃xGx", ""), ("", "pr1 ui pr2 mp eg dd")])
        self.assertTrue(rep.complete, bad(rep))
        rep = run(["Fa", "∃xFx→Q"], "Q", [("Show Q", ""), ("Q", "pr1 eg pr2 mp dd")])
        self.assertTrue(rep.complete, bad(rep))
        rep = run(["∀x∀y(L(xy)→∼H(yx))"], "∃x∃y(L(xy)→∼H(yx))",
                  [("Show ∃x∃y(L(xy)→∼H(yx))", ""), ("L(ij)→∼H(ji)", "Pr 1 UI UI"),
                   ("∃x∃y(L(xy)→∼H(yx))", "2 eg eg dd")])
        self.assertTrue(rep.complete, bad(rep))

    def test_blank_closing_rows(self):
        rep = run(["∀x(Fx→Gx)", "Fa"], "∃xGx",
                  [("Show ∃xGx", ""), ("Ga", "pr1 ui pr2 mp"), ("", "2 eg dd")])
        self.assertTrue(rep.complete, bad(rep))
        # a blank row with rules stands for what the closing needs, nothing else
        rep = run(["∀x(Fx→Gx)", "Fa"], "∃xHx",
                  [("Show ∃xHx", ""), ("Ga", "pr1 ui pr2 mp"), ("", "2 eg dd")])
        self.assertFalse(rep.complete)

    def test_sentential_problems_are_unchanged(self):
        rep = check([parse("P")], parse("P"), [("Show P", ""), ("P", "pr1 ui dd")])
        self.assertIn("is not a rule I know", rep.lines[1].message)
        rep = check([parse("P")], parse("P"), [("Show P", ""), ("∀xFx", "pr1 r")])
        self.assertIn("only sentence letters and connectives", rep.lines[1].message)
        rep = check([parse("P")], parse("P"), [("Show P", ""), ("P", "pr1 ud")])
        self.assertIn("is not a rule I know", rep.lines[1].message)


class RuleFunctions(unittest.TestCase):
    def test_free_for_and_substitution(self):
        f = parse("∀y(Fx→L(xy))")
        self.assertEqual(qr.substitute(f, "x", Name("a")), parse("∀y(Fa→L(ay))"))
        self.assertFalse(qr.free_for(Var("y"), "x", f))
        self.assertTrue(qr.free_for(Var("z"), "x", f))
        self.assertEqual(qr.substitute(parse("∀xFx∧Gx"), "x", Name("b")), parse("∀xFx∧Gb"))

    def test_rule_results_are_sound_on_many_inputs(self):
        """Every accepted ui, eg, qn and av step is valid: no model of size 1-3 (free variables under
        every assignment) makes its input true and its result false."""
        srcs = ["∀x(Fx→Gx)", "∀x∃yL(xy)", "∃x∀yL(xy)", "∀xL(xx)", "∼∀x∼Fx", "∼∃x(Fx∧Gx)", "∀x∼L(xa)",
                "∃x∼Fx", "∀y(Fy∨∃xL(xy))", "L(ab)", "Fa∧Ga", "L(xy)", "∀yL(xy)", "Ff(a)", "L(f(x)x)",
                "∀x(Fx∧Gy)", "∀x∃yL(xy)", "L(xx)", "∀y∼∃xL(xy)"]
        terms = [Name("a"), Name("b"), Var("x"), Var("y"), Var("z"), Op("f", (Var("x"),)),
                 Op("f", (Name("a"),)), Op("f", (Var("y"),))]
        targets = [parse(e) for e in [
            "∃x(Fx→Gx)", "∃xL(xx)", "∃yL(ay)", "∃xL(xb)", "∃x(Fx∧Gx)", "∃z(Fa∧Gz)", "∃xFx", "∃yL(xy)",
            "∃zL(f(z)z)", "∃xL(xf(x))", "∃yL(yy)", "∃zL(zx)", "∃yL(xy)", "∃x∀yL(xy)", "∃y∀yL(yy)",
            "∃zFf(z)", "∃xFf(a)", "∃zL(zz)", "∃y(Fy∧Gy)", "∃x∃yL(xy)", "∃y∼∃xL(xy)", "∃zL(f(x)z)"]]
        checked = rejected = 0
        for s in srcs:
            src = parse(s)
            outs = set(targets)
            if isinstance(src, Quant):
                outs |= {qr.substitute(src.sub, src.var, t) for t in terms}       # ui, with captures
                outs |= {Quant(src.q, v, qr.substitute(src.sub, src.var, Var(v))) for v in "xyzw"}  # av
            outs |= qr.qn_results(src) | qr.qn_lumped(src)
            for out in sorted(outs, key=str):
                if any(qr.check(r, src, out) == "" for r in ("ui", "eg", "qn", "av")):
                    checked += 1
                    self.assertIsNone(countermodel([src], out), (s, str(out)))
                else:
                    rejected += 1
        self.assertGreater(checked, 60)
        self.assertGreater(rejected, 300)


class ReviewFindings(unittest.TestCase):
    """Cases from the gate 3e review (reviews/gate3e_predicate_derivation.report.md)."""

    def test_ei_newness_counts_rejected_rows(self):
        for row in [("Gi", "!"), ("Gi", "pr1 r"), ("Show Gi", "pr1")]:
            rep = run(["∃xFx"], "∃yFy", [("Show ∃yFy", ""), row, ("Fi", "pr1 ei"), ("∃yFy", "3 eg dd")])
            self.assertIn("i is not a new variable", dict(bad(rep))[3], row)

    def test_vacuous_ei_still_needs_a_free_letter(self):
        every = "".join("∀" + v for v in "ijklmnopqrstuvwxyz") + "P"
        rep = run(["∃xP", every], "P", [("Show P", ""), ("P", "pr1 ei"), ("", "2 dd")])
        self.assertIn("every variable letter", dict(bad(rep))[2])
        self.assertTrue(run(["∃xP"], "P", [("Show P", ""), ("P", "pr1 ei"), ("", "2 dd")]).complete)

    def test_av_must_change_the_letter(self):
        rep = run(["∀xP"], "∀xP", [("Show ∀xP", ""), ("∀xP", "pr1 av dd")])
        self.assertIn("another variable", dict(bad(rep))[2])

    def test_written_terms_join_the_pool(self):
        rep = run(["∀x(Fx→P)", "∀yFy"], "P", [("Show P", ""), ("", "pr1 ui/a pr2 ui mp dd")])
        self.assertTrue(rep.complete, bad(rep))

    def test_slash_terms_are_read_as_typed(self):
        rep = run(["∀xFx"], "Fb(ai)", [("Show Fb(ai)", ""), ("Fb(ai)", "pr1 ui/b(a,,i) dd")])
        self.assertFalse(rep.complete)
        for just in ["pr1 ui/b‹ai› dd", "pr1 ui/b(ai), dd", "pr1, ui/b(ai). dd"]:
            self.assertTrue(run(["∀xFx"], "Fb(ai)", [("Show Fb(ai)", ""), ("Fb(ai)", just)]).complete, just)

    def test_round2_punctuation_before_a_bracket_is_refused(self):
        for just in ["pr1 ui/b.(ai) dd", "pr1 ui/b,(ai) dd"]:
            rep = run(["∀xFx"], "Fb(ai)", [("Show Fb(ai)", ""), ("Fb(ai)", just)])
            self.assertFalse(rep.complete, just)
        rep = run(["∀x(Fx→P)", "∀yFy"], "P", [("Show P", ""), ("P", "pr1 ui/b.[a,c‹d,a›] pr2 ui mp dd")])
        self.assertFalse(rep.complete)
        rep = run(["∀x(Fx→P)", "∀yFy"], "P", [("Show P", ""), ("P", "pr1 ui/b[a,c‹d,a›]. pr2 ui mp dd")])
        self.assertTrue(rep.complete, bad(rep))

    def test_round2_freshness_reads_rows_as_the_checker_does(self):
        for row in [("Gi.", "!"), ("Show Gi.", "pr1")]:
            rep = run(["∃xFx"], "∃yFy", [("Show ∃yFy", ""), row, ("Fi", "pr1 ei"), ("∃yFy", "3 eg dd")])
            self.assertIn("i is not a new variable", dict(bad(rep))[3], row)
        rep = run(["∃xFx"], "∃yFy", [("Show ∃yFy", ""), ("Show ∃xFx", ""), ("∃xFx", "pr1"), (None, "3 dd"),
                                      ("Fi", "2 ei"), ("∃yFy", "5 eg dd")])
        self.assertTrue(rep.complete, bad(rep))

    def test_round2_deep_terms_are_fast(self):
        import time
        for depth in (30, 80):
            width = (190 - depth) // 2
            term = "a(" * depth + "a" + ")" * depth
            start = time.perf_counter()
            rep = run(["∀x∀yF(" + "x" * width + "y" * width + term + ")"], "Fa",
                      [("Show Fa", ""), ("Fa", "pr1 ui ui r dd")])
            self.assertFalse(rep.complete)
            self.assertLess(time.perf_counter() - start, 1.0, depth)
            self.assertLessEqual(len(rep.lines[1].message), 610)

    def test_long_line_is_fast(self):
        import time
        prefix = "∃y" * 62
        term = "a(" * 35 + "a" + ")" * 35
        conclusion = prefix + "F(" + "b" * 25 + term + ")"
        start = time.perf_counter()
        rep = run(["∀x" + prefix + "F(" + "x" * 25 + term + ")"], conclusion,
                  [("Show " + conclusion, ""), (conclusion, "pr1 ui/b dd")])
        self.assertTrue(rep.complete)
        self.assertLess(time.perf_counter() - start, 1.0)


class MidLineAvAndEg(unittest.TestCase):
    """A combined line whose av or eg stands before the last rule (gate-3f round 2, finding 5): the
    intermediate sentence may need a variable that no sentence of the line has."""

    def test_av_then_ui(self):
        for just in ("pr1 av ui/a dd", "pr1 av ui dd", "pr1 av av ui/a dd"):
            rep = run(["∀xFx"], "Fa", [("Show Fa", ""), ("Fa", just)])
            self.assertTrue(rep.complete, (just, bad(rep)))

    def test_eg_then_av(self):
        for just in ("pr1 eg av dd", "pr1 eg av av dd"):
            rep = run(["Fa"], "∃yFy", [("Show ∃yFy", ""), ("∃yFy", just)])
            self.assertTrue(rep.complete, (just, bad(rep)))

    def test_same_as_the_split_lines(self):
        rep = run(["∀xFx"], "Fa", [("Show Fa", ""), ("∀zFz", "pr1 av"), ("Fa", "2 ui/a dd")])
        self.assertTrue(rep.complete, bad(rep))
        rep = run(["Fa"], "∃yFy", [("Show ∃yFy", ""), ("∃zFz", "pr1 eg"), ("∃yFy", "2 av dd")])
        self.assertTrue(rep.complete, bad(rep))

    def test_longer_line(self):
        rep = run(["∀x∀yL(xy)"], "∃z∃wL(zw)",
                  [("Show ∃z∃wL(zw)", ""), ("∃z∃wL(zw)", "pr1 av ui/a ui/b eg av eg dd")])
        self.assertTrue(rep.complete, bad(rep))

    def test_still_rejects_what_does_not_follow(self):
        cases = [(["∀xFx"], "Ga", "pr1 av ui/a dd"),
                 (["Fa"], "∃yGy", "pr1 eg av dd"),
                 (["Fa"], "∀yFy", "pr1 eg av dd"),          # av keeps the quantifier
                 (["∃xFx"], "Fa", "pr1 av ui/a dd"),         # ui needs a universal
                 (["∀xL(xa)"], "L(ba)∧Fa", "pr1 av ui/b dd"),
                 (["L(ab)"], "∃y∃yL(yy)", "pr1 eg av eg dd")]
        for premises, conclusion, just in cases:
            self.assertIsNotNone(countermodel([parse(x) for x in premises], parse(conclusion)),
                                 (premises, conclusion))
            rep = run(premises, conclusion, [(f"Show {conclusion}", ""), (conclusion, just)])
            self.assertFalse(rep.complete, (premises, conclusion, just))
            self.assertEqual([n for n, _m in bad(rep)], [2])

    def test_no_capture_through_a_new_letter(self):
        # ∀x∃yL(xy): av may not move x to y, and a new letter must not be captured either
        rep = run(["∀x∃yL(xy)"], "∃yL(yy)", [("Show ∃yL(yy)", ""), ("∃yL(yy)", "pr1 av ui/y dd")])
        self.assertFalse(rep.complete)
        self.assertIsNotNone(countermodel([parse("∀x∃yL(xy)")], parse("∃yL(yy)")))


class ReviewGate3k(unittest.TestCase):
    """Findings of the derivation re-review (reviews/gate3k1_derivation_rereview.report.md)."""

    def test_a_run_of_punctuation_inside_a_slash_term(self):
        for term in ("b..(ai)", "b,,(ai)", "b.,(ai)", "b,. (ai)"):
            rep = run(["∀xFx"], "Fb(ai)", [("Show Fb(ai)", ""), ("Fb(ai)", f"pr1 ui/{term} dd")])
            self.assertFalse(rep.complete, term)
        for term in ("b(ai)", "b(ai).", "b(a,i),"):
            rep = run(["∀xFx"], "Fb(ai)", [("Show Fb(ai)", ""), ("Fb(ai)", f"pr1 ui/{term} dd")])
            self.assertTrue(rep.complete, (term, bad(rep)))

    def test_eg_then_qn(self):
        rep = run(["∼Fa"], "∼∀yFy", [("Show ∼∀yFy", ""), ("∼∀yFy", "pr1 eg qn dd")])
        self.assertTrue(rep.complete, bad(rep))
        rep = run(["Fa"], "∼∀yFy", [("Show ∼∀yFy", ""), ("∼∀yFy", "pr1 eg qn dd")])
        self.assertFalse(rep.complete)

    def test_a_bounded_search_asks_to_split(self):
        lines = [("Show ∃p(Dp∧Lp)", ""), ("Dc", "pr3 av ui/c"), ("Li", "pr2 ei/i"), ("Di", "pr3 ui/i"),
                 ("∃p(Dp∧Lp)", "3 4 adj eg av dd")]
        rep = run(["∃lDl", "∃tLt", "∀wDw"], "∃p(Dp∧Lp)", lines)
        self.assertEqual([n for n, _m in bad(rep)], [5])
        self.assertIn("lines of their own", bad(rep)[0][1])
        split = lines[:4] + [("Di∧Li", "3 4 adj"), ("∃j(Dj∧Lj)", "5 eg"), ("∃p(Dp∧Lp)", "6 av dd")]
        self.assertTrue(run(["∃lDl", "∃tLt", "∀wDw"], "∃p(Dp∧Lp)", split).complete)
        # a single rule gets no such hint: its verdict is exact
        rep = run(["Fa"], "∃yGy", [("Show ∃yGy", ""), ("∃yGy", "pr1 eg dd")])
        self.assertNotIn("lines of their own", bad(rep)[0][1])

    def test_long_sentences_with_eg_or_av_mid_line_are_quick(self):
        import time
        term = "a(" * 45 + "a" + ")" * 45
        premise = "∀x∃y∃yF(" + "x" * 141 + term + ")"
        goal = "∃z∃y∃yF(" + "b" * 141 + term + ")"
        start = time.perf_counter()
        rep = run([premise], goal, [(f"Show {goal}", ""), (goal, "pr1 ui/b eg av dd")])
        self.assertLess(time.perf_counter() - start, 1.0)
        self.assertFalse(rep.complete)
        self.assertIn("line of its own", bad(rep)[0][1])
        split = [(f"Show {goal}", ""), ("∃y∃yF(" + "b" * 141 + term + ")", "pr1 ui/b"),
                 ("∃i∃y∃yF(" + "b" * 141 + term + ")", "2 eg"), (goal, "3 av dd")]
        self.assertTrue(run([premise], goal, split).complete)


if __name__ == "__main__":
    unittest.main()
