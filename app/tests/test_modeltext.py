"""The text form of a model (phl245/logic/modeltext.py): what is read, every error, and round trips with
describe_model and format_model."""
import itertools
import random
import unittest

from phl245.logic.models import Model, describe_model, signature
from phl245.logic.modeltext import (MAX_UD, ModelTextError, format_model, letters_help,
                                    parse_model_text, skeleton)
from phl245.logic.syntax import parse

SIG = signature([parse("∀x(Fx → ∃yL(xy))"), parse("Ga ∨ P")])     # F, G one-place, L two-place, a, P


def read(text, sig=SIG):
    return parse_model_text(text, sig)


class Reads(unittest.TestCase):
    def test_the_lecturers_layout(self):
        m = read("UD: {0, 1}\nF: {0}\nG: {1}\nL: {(0,0), (0,1), (1,1)}\na: 0\nP: T")
        self.assertEqual(m, Model(2, {"F": {0}, "G": {1}, "L": {(0, 0), (0, 1), (1, 1)}}, {"P": True},
                                  {"a": 0}))

    def test_forgiving_about_spaces_braces_and_commas(self):
        want = read("UD: {0, 1}\nF: {0, 1}\nG: { }\nL: {(0,1)}\na: 1\nP: F")
        for text in [
            "UD:{0,1}\nF:{0,1}\nG:{}\nL:{(0,1)}\na:1\nP:F",
            "  UD : { 0 , 1 }  \n F: {0 1}\nG: ∅\nL: {(0 1)}\n a: 1 \nP: false",
            "UD: {0, 1\nF: {0, 1\nG: {}\nL: {(0,1)\na: 1\nP: f",          # sets left open, as on the boards
            "UD: 0, 1\nF: 0, 1\nG: {  }\nL: (01)\na: 1\nP = F",                # no braces at all; G(01) style
            "UD = {0,1}; F = {0,1}; G = { }; L = {(0,1)}; a = 1; P = F",       # one line, semicolons
            "UD: {1, 0}\nF¹: {1, 0, 1}\nG¹: { }\nL²: {(0,1), (0,1)}\na⁰: 1\nP: FALSE",   # superscripts, repeats
            "\n\nUD: {0,1}\n\nF1: {0,1}\nG1: {}\nL2: {(0,1)}\na0: 1\nP: ⊥\n",
        ]:
            self.assertEqual(read(text), want, text)

    def test_an_unfinished_set_is_not_the_empty_set(self):
        # review gate 3j, finding 2: on the boards a lone "{" is a set not yet filled in
        for g in ("{", "}", " { "):
            with self.assertRaises(ModelTextError) as cm:
                read(f"UD: {{0, 1}}\nF: {{0, 1}}\nG: {g}\nL: {{(0,1)}}\na: 1\nP: F")
            self.assertIn("not finished", str(cm.exception))

    def test_members_need_a_separator(self):
        for f, l in (("{(0)1}", "{(0,1)}"), ("{0(1)}", "{(0,1)}"), ("{0, 1}", "{(0,1)(1,1)}")):
            with self.assertRaises(ModelTextError) as cm:
                read(f"UD: {{0, 1}}\nF: {f}\nG: {{ }}\nL: {l}\na: 1\nP: F")
            self.assertIn("runs two members together", str(cm.exception))

    def test_board_name_with_superscript_zero(self):
        sig = signature([parse("Bc")])
        self.assertEqual(read("UD: {0, 1}\nB¹: {0}\nC⁰: 0", sig), Model(2, {"B": {0}}, {}, {"c": 0}))

    def test_one_member_and_the_largest_universe(self):
        sig = signature([parse("∃xFx")])
        self.assertEqual(read("UD: {0}\nF: {0}", sig).size, 1)
        self.assertEqual(read("UD: {0, 1, 2, 3}\nF: {3}", sig).size, MAX_UD)

    def test_a_one_tuple_is_a_member(self):
        sig = signature([parse("∃xFx")])
        self.assertEqual(read("UD: {0, 1}\nF: {(1)}", sig), Model(2, {"F": {1}}))


class Errors(unittest.TestCase):
    def problems(self, text, sig=SIG):
        with self.assertRaises(ModelTextError) as cm:
            parse_model_text(text, sig)
        return cm.exception.problems

    def one(self, text, *words, sig=SIG):
        problems = self.problems(text, sig)
        self.assertEqual(len(problems), 1, problems)
        for w in words:
            self.assertIn(w, problems[0])
        return problems[0]

    BASE = {"UD": "{0, 1}", "F": "{0}", "G": "{ }", "L": "{(0,1)}", "a": "0", "P": "T"}

    def text(self, **change):
        lines = dict(self.BASE)
        for k, v in change.items():
            if v is None:
                del lines[k]
            else:
                lines[k] = v
        return "\n".join(f"{k}: {v}" for k, v in lines.items())

    def test_the_base_is_good(self):
        read(self.text())

    def test_tuple_of_the_wrong_length(self):
        msg = self.one(self.text(L="{(0,1), (0,1,1)}"), "Line 4 (L)", "(0,1,1)", "three members",
                       "two-place", "exactly two")
        self.assertIn("(0,1)", msg)

    def test_single_member_in_a_two_place_predicate(self):
        self.one(self.text(L="{0, (1,1)}"), "two-place", "ordered pair", "not the single member 0")

    def test_tuple_in_a_one_place_predicate(self):
        self.one(self.text(F="{(0,1)}"), "one-place", "not of ordered tuples like (0,1)")

    def test_member_outside_the_ud(self):
        self.one(self.text(F="{0, 2}"), "Line 2 (F)", "2 is not a member of the UD {0, 1}")
        self.one(self.text(L="{(0,3)}"), "in (0,3), 3 is not a member of the UD {0, 1}")
        self.one(self.text(a="5"), "Line 5 (a)", "5 is not a member of the UD {0, 1}")
        self.one(self.text(F="{01}"), "01 is not a member")

    def test_letter_the_sentences_do_not_use(self):
        self.one(self.text() + "\nH: {0}", "Line 7 (H)", "do not use the predicate letter H",
                 "Take this line out")
        self.one(self.text() + "\nb: 0", "do not use the name letter b")
        self.one(self.text() + "\nQ: T", "do not use the sentence letter Q")

    def test_missing_letters(self):
        self.one(self.text(G=None), "one-place predicate letter G", "no extension", "G: { }")
        self.one(self.text(L=None), "two-place predicate letter L", "L: {(0,1)}")
        self.one(self.text(a=None), "name letter a", "no member", "a: 0")
        self.one(self.text(P=None), "sentence letter P", "P: T or P: F")

    def test_every_problem_is_listed(self):
        problems = self.problems(self.text(F="{2}", a="{0}", P="maybe", G=None))
        self.assertEqual(len(problems), 4, problems)

    def test_name_with_set_brackets(self):
        self.one(self.text(a="{0}"), "name letter", "no set brackets", "a: 0")

    def test_name_with_nothing_or_text(self):
        self.one(self.text(a=""), "give the member that a picks out")
        self.one(self.text(a="zero"), "give it one member of the UD")

    def test_sentence_letter_value(self):
        self.one(self.text(P="yes"), "sentence letter: give it T or F")

    def test_universe_problems(self):
        self.one(self.text(UD=None), "Start with the universe of discourse")
        self.one(self.text(UD="{1, 2}"), "numbered from 0 with no gaps", "{0, 1}")
        self.one(self.text(UD="{0, 2}"), "numbered from 0 with no gaps")
        self.one(self.text(UD="{}"), "at least one member")
        self.one(self.text(UD="{a, b}"), "cannot be part of a set here")
        self.one(self.text(UD="{(0,1)}"), "lists members, not ordered tuples")
        self.assertIn("at most 4", self.problems(self.text(UD="{0,1,2,3,4}"))[0])

    def test_given_twice(self):
        self.one(self.text() + "\nF: {1}", "F is given twice (also on line 2)")
        self.one(self.text() + "\nUD: {0}", "the UD is given twice")

    def test_empty_extension_must_be_written(self):
        self.one(self.text(G=""), "nothing after the colon", "G: { }")

    def test_identity_is_not_part_of_a_model(self):
        self.one(self.text() + "\n=: {(0,0), (1,1)}", "identity is not part of a model")

    def test_not_a_line(self):
        self.one(self.text() + "\nFx is true", "is not a line of a model")
        self.one(self.text() + "\nx: 0", "Variables (i to z) get no value")

    def test_places_marked_wrongly(self):
        self.one(self.text().replace("L: ", "L³: "), "L is two-place in the sentences", "three-place")
        self.one(self.text().replace("a: ", "a¹: "), "takes no places")

    def test_unclosed_tuple_and_stray_bracket(self):
        self.one(self.text(L="{(0,1, (1,1)}"), "inside an ordered tuple")
        self.one(self.text(L="{(0,1}"), "never closed")
        self.one(self.text(L="{0,1)}"), "with no “(” before it")
        self.one(self.text(L="{()}"), "empty tuple")
        self.one(self.text(F="{{0}}"), "a set inside a set")

    def test_operations_are_refused(self):
        with self.assertRaises(ModelTextError) as cm:
            parse_model_text("UD: {0}", signature(parse("Fa(b)")))
        self.assertIn("operation", str(cm.exception))

    def test_too_long(self):
        with self.assertRaises(ModelTextError):
            parse_model_text("UD: {0}\n" + " " * 5000, SIG)


class RoundTrip(unittest.TestCase):
    def random_models(self, rng, count):
        for _ in range(count):
            size = rng.randint(1, MAX_UD)
            members = range(size)
            pairs = list(itertools.product(members, repeat=2))
            yield Model(size, {"F": {d for d in members if rng.random() < 0.5},
                               "G": {d for d in members if rng.random() < 0.3},
                               "L": {t for t in pairs if rng.random() < 0.4}},
                        {"P": rng.random() < 0.5}, {"a": rng.randrange(size)})

    def test_describe_model_reads_back(self):
        for m in self.random_models(random.Random(9), 300):
            self.assertEqual(parse_model_text(describe_model(m), SIG), m, describe_model(m))

    def test_format_model_reads_back(self):
        for m in self.random_models(random.Random(10), 300):
            self.assertEqual(parse_model_text(format_model(m), SIG), m, format_model(m))

    def test_format_model_layout(self):
        m = Model(3, {"F": {1, 2}, "G": set(), "M": {(0, 0), (1, 2)}}, {"P": True}, {"a": 0})
        self.assertEqual(format_model(m), "UD: {0, 1, 2}\nF: {1, 2}\nG: { }\nM: {(0,0), (1,2)}\na: 0\nP: T")

    def test_format_model_fills_in_letters_of_the_signature(self):
        sig = signature(parse("∀x(Fx → Gx)"))
        self.assertEqual(format_model(Model(1, {"F": set()}), sig), "UD: {0}\nF: { }\nG: { }")

    def test_skeleton_lists_every_letter(self):
        text = skeleton(SIG)
        self.assertEqual(text, "UD: {0, 1}\nF: { }\nG: { }\nL: { }\na: \nP: ")
        problems = None
        try:
            parse_model_text(text, SIG)
        except ModelTextError as err:
            problems = err.problems
        self.assertEqual(len(problems), 2)        # a and P still need values
        self.assertIn("two-place", letters_help(SIG))


if __name__ == "__main__":
    unittest.main()
