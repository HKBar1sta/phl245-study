# Content files: `phl245/content/unitN.json`

One JSON file per unit. `python3 tools/validate_content.py` must pass before a build.

```json
{
  "unit": 2,
  "title": "Sentential semantics",
  "sections": [ { "id": "u2-s1", "heading": "…", "blocks": [ BLOCK, … ] } ],
  "cards":    [ { "id": "u2-c1", "front": "…", "back": "…", …COMMON } ],
  "quiz":     [ QUESTION, … ],
  "drills":   [ DRILL, … ]
}
```

## COMMON fields (on every block, card, question and drill)

| field | values | meaning |
|---|---|---|
| `source` | `"lecture"`, `"textbook"`, `"app"` | where the content comes from. `app` = written for this app (an exercise or a connecting sentence), never a claim about what the lecturer said |
| `certainty` | `"clear"`, `"inferred"`, `"unclear"` | `clear`: plainly said in the cited passage. `inferred`: rebuilt from speech (e.g. a formula shown on screen). `unclear`: the caption is garbled or incomplete |
| `cite` | list of `{"v": "<video id>", "t": "mm:ss"}` and/or `{"b": "ch2 §8"}` | required and non-empty unless `source` is `app`. `t` is the timestamp that starts the transcript paragraph. `b` is a Parsons chapter and section |

Rules:
- Never invent. Every `lecture` item must be supported by its cited passage; if a detail is not in the passage,
  leave it out or mark the item `inferred` / `unclear`.
- `source: "app"` items must have `certainty: "clear"` and must be checkable from a rule stated elsewhere in the
  unit (give that rule's citation in `cite` if there is one).
- Quiz questions and drills are graded, so they must be `certainty: "clear"`. Do not build a graded item on a
  reconstructed formula or example; write an `app` exercise that applies the cited rule instead.
- Plain text only (no Markdown, no HTML). Write formulas with ∼ ∧ ∨ → ↔ ∀ ∃, in the course's informal notation.
- Ids are unique and start with `u<unit>-`.

## BLOCK (inside a section)

- `{"type": "text", "text": "…"}` a paragraph.
- `{"type": "list", "items": ["…", "…"]}` bullet points.
- `{"type": "formula", "formulas": ["P ∨ Q", "∼P → Q"], "caption": "…"}` each formula must parse.
- `{"type": "table", "head": ["…"], "rows": [["…"]]}` every row as long as the head.
- `{"type": "example", "prompt": "…", "steps": ["…"], "answer": "…"}` a worked example.
plus the COMMON fields.

## QUESTION

- Multiple choice: `{"id", "type": "mc", "prompt", "options": ["…", "…", "…", "…"], "answer": 0, "explain"}`
  2 to 5 options; `answer` is the index of the one correct option; the others must be clearly wrong.
  An option that looks like a formula must parse, and when any option does, a lone capital letter option must be a
  sentence letter (P to Z). Questions about notation or well-formedness (prompt contains "well-formed", "notation",
  "informal" or "official") are exempt, since they offer ill-formed strings on purpose.
- True/false: `{"id", "type": "tf", "prompt", "answer": true, "explain"}`
plus the COMMON fields. `explain` says why, in one or two sentences.

## DRILL (symbolization)

`{"id", "english": "…", "scheme": {"P": "it rains", "Q": "…"}, "answer": "P → Q", "explain": "…"}`
plus the COMMON fields. `answer` must parse and use only letters of the scheme. The app accepts any answer that is
truth-table equivalent to `answer` and uses only the scheme's letters. A sentential drill has no `alternatives`.

### Predicate drills (Unit 5 on)

A drill is a predicate drill when its scheme has a predicate letter, a name or an operation symbol, that is, a key
that is not a sentence letter. A drill whose scheme has only sentence letters is a sentential drill, graded by truth
table: its answer must be sentential (a quantifier, predicate letter, name or identity in the answer is a content
error: "a predicate drill needs a predicate letter or a name"), and in the app an attempt with a quantifier is an
'error' ("use sentence letters and connectives only").

```json
{"id": "u5-d1", "english": "Alice loves every frog.",
 "scheme": {"F1": "{1} is a frog", "L2": "{1} loves {2}", "a": "Alice"},
 "answer": "∀x(Fx → L(ax))",
 "alternatives": ["∼∃x(Fx ∧ ∼L(ax))"],
 "explain": "…"}
```

`scheme` keys:
- a sentence letter `P` … `Z`: the value is the sentence it stands for;
- a predicate letter `A` … `O` followed by its number of places, `F1`, `L2`, `D3`: the value marks the places
  `{1}`, `{2}` … as on the lecturer's slides (`D³: {1} drives {2} to {3}`, slide at about 5:00 in 6k5HZo-IRyU, research/frames/6k5HZo-IRyU.md), and must use
  exactly `{1}` up to its number of places. The app shows it as `L: {1} loves {2}`. One key per letter;
- a name `a` … `h`: the value is who or what it names. `e0` is also accepted for the name `e` (the slides write
  names with a superscript 0, `e⁰: Tom`, research/frames/jUQhAf-4RkI.md);
- an operation symbol: a letter `a` … `h` followed by its number of places `1`, `2` or `3`, `a1`, `h2`: the value
  marks its places `{1}` … `{n}` exactly, like a predicate (`a¹: the cousin of {1}` on the slides). The app shows it
  as `a: the cousin of {1}`, after the names. A lower-case letter is a name or an operation symbol, never both: one
  key per letter (`a` and `a1` together are an error). In a sentence an operation always takes its terms in
  brackets, `L(a(e)e)`; a name never does.
Identity (`=`, `≠`) may be used freely in answers and alternatives; it needs nothing in the scheme.

`answer` and every entry of the optional `alternatives` list must parse, be sentences (no free variable) and use
exactly the scheme's letters, each predicate letter and operation symbol with its number of places (a name used as an
operation symbol, or the reverse, is an error). A drill lists at most 12 alternatives, none the same as `answer` or
as another alternative apart from the letters of bound variables.

A **monadic** drill is one whose `answer` uses only sentence letters, one-place predicate letters and names (no
identity, no predicate of two or more places, no operation symbol). For these, logical equivalence is decided
exactly (`phl245/logic/models.py`, `decide_monadic`; the proof is in the comment above it), so
`tools/validate_content.py` requires every alternative to be monadic too and to be decided equivalent to `answer`;
an alternative that is not equivalent (the model is shown, of any size) or that is too large to decide is an error.

For other drills (a predicate of two or more places, identity or an operation symbol) the app cannot decide
equivalence, so **an alternative on such a drill is not proved by the app. It is reviewed content: an independent
reviewer must prove it equivalent to `answer`, and only then is it marked as reviewed.** The app trusts every listed
alternative: it awards "correct" to a student's sentence that matches one, without any check of its own. A model
search cannot stand in for the proof: a difference can need a larger universe than any search reaches (`a≠a ∨` "there
are at least six things" differs from `a≠a` only in models with six or more members).

The reviewed alternatives are listed in `tools/reviewed_alternatives.json` (in the project, not shipped):
`{"format": 1, "note": ..., "reviewed": {KEY: label}}`, where KEY is the sha256 of the answer and the alternative,
each in official notation, and the scheme's letters with their numbers of places (not their texts); the label (drill
id and alternative) is for people only. `tools/validate_content.py` **fails for every alternative on such a drill that
is not in the list**, with the message that it needs an independent proof. After the proof:

    python3 tools/validate_content.py --mark-reviewed u7-d21      # the current alternatives of that drill
    python3 tools/validate_content.py --mark-reviewed-all         # of every drill that is not monadic

then validates as usual. Changing the answer, an alternative or a scheme letter's places makes a new key, which needs
a new review. Monadic drills need no listing (their alternatives are decided exactly). The list was seeded with the
175 alternatives on the non-monadic drills of `unit7.json`, proved in `reviews/gate4c_content_u7_round2.report.md`
(that review counts 177 alternatives in the unit: two of them are on monadic drills); no other unit has an
alternative on a drill that is not monadic.

The validator also searches for a difference, as a disproof step, much harder than the app does at grading time
(validation is offline): every model with 1 to 5 members as far as its work cap allows, otherwise a random sample of
about two million models per size, with three seeds (`hard_difference` in `tools/validate_content.py`). An
alternative with any difference found is an error and the model is printed (instead of the missing review).

How the app grades a predicate answer (`phl245/logic/practice.py`, `judge_predicate_symbolization`):
- **error** first, when it is not a sentence over the scheme (not well formed, a letter outside the scheme, a
  predicate with the wrong number of terms, a free variable);
- **correct** when it is `answer` or an alternative apart from the letters of bound variables (∀y(Fy → Gy) for
  ∀x(Fx → Gx)); when it matches an alternative the message says it is one of the accepted symbolizations;
- monadic drills (the answer and the student's sentence both monadic): **correct** for any sentence over the scheme
  that is logically equivalent to `answer`, and **wrong** for any other, with a model where the two differ. This
  is decided exactly, not by sampling. Only if the decision would take too long (many predicate letters with
  quantifiers nested inside one another, or very many quantified parts) does the app fall back to the rules
  below;
- many-place, identity and operation drills (an operation symbol or identity is outside the monadic fragment): **wrong** when the model search finds a model where it and `answer`
  differ in truth value (the model is shown); **not verified** otherwise: no difference was found in the small
  models tried, which is not a proof, so it is never counted as correct or saved as an attempt. List common
  equivalent forms in `alternatives` so that students who write them get "correct" (each proved and marked as
  reviewed, above).

`alternatives` still matter for monadic drills: the "Show an answer" panel lists them as also accepted.

# Unit 9 problems: `phl245/content/models.json`

The Models tool (Tools → Models, `phl245/ui/models_page.py`) reads its problems from this file. It is an object
`{"note": "...", "problems": [PROBLEM, ...]}`; the note is for authors and is not shown.

## PROBLEM
| field | required | meaning |
|---|---|---|
| `id` | yes | unique, starts `mdl-`; drafts are saved under `models:<id>`, attempts recorded under unit 9 with the first 60 characters |
| `group` | yes | shown before the title in the chooser: `From the lectures, Unit 9` or `Practice` |
| `kind` | yes | `invalid` (give a model with every premise true and the conclusion false), `consistent` (a model with every sentence true; with one sentence: make it true, so it is not a contradiction) or `expansion` (type the truth-functional expansion over the UD) |
| `premises`, `conclusion` | `invalid` only | a list of sentences (may be empty) and one sentence |
| `sentences` | `consistent`, `expansion` | a non-empty list of sentences; an expansion problem asks for each one's expansion |
| `ud` | see below | `invalid`/`consistent`: the number of members of the lecturer's model (lecture items) or of the model the app's tests found (app items), 1 to 4; `expansion`: the number of members to expand over, 1 to 3 |
| `source` | yes | `lecture` or `app` |
| `title`, `cite` | lecture items | the video's title and `[{"v": video id, "t": "mm:ss"}]`, checked like the citations in the unit files |
| `level` | app items | 1, 2 or 3 (graded difficulty) |
| `note` | no | for authors and reviewers; not shown |

`ud` is required on app items and on every expansion problem. For an app `invalid` or `consistent` item the page
says that the app checked that a model with exactly `ud` members exists; `tools/validate_content.py` finds one of
exactly that size by search and checks it, and fails otherwise. Sentences are written in the course notation and must
be closed, use each letter with one number of places, and have no operation symbol (no board in Unit 9 gives an
operation a table, so models here have none). Expansion problems must fit the grading limits: at most 12 atomic
parts in the expansion and at most 200 symbols, so that a student can type it.

Lecture items copy the board exactly (spaces aside); `tests/test_models_content.py` checks that the sentences stand
together, in the problem's order (premises, then `∴` and the conclusion), on one line of the board section the
citation points to (the section of each lecture problem is listed in `BOARD_SECTIONS` there, and the cited time must
fall within that section's times). Nothing but the problem is stored: the tests find a model of at most `ud`
members for every `invalid` and `consistent` problem (exactly `ud` for app items), and check every lecturer's own
model, recorded in `tests/fixtures/board_models.json`, against what the board claims.

`tools/validate_content.py` checks the shape, ids, sentences, limits and citations, and that every app model problem
has a model of exactly its `ud` members.

## The model a student types
One line per letter, as the lecturer writes a model; the parser (`phl245/logic/modeltext.py`) is forgiving about
spaces, braces and commas, and names each problem it finds:

    UD: {0, 1}
    F: {0}
    L: {(0,0), (0,1), (1,1)}
    a: 0
    P: T

Members are the numerals 0, 1, 2, …, written with the ordinary digits 0 to 9 and no leading zero (`²`, `０` and
`00` are errors), the same rule for the UD, set members, ordered tuples and name letters; the UD must be {0, …, n−1}
with at most 4 members. Members are separated by commas or spaces; a comma with no member on one side (`{,}`,
`{0,,1}`, `(0,1,)`) is an error. An empty extension is `F: { }` (or `{}` or `∅`). A superscript or number after a
letter gives its number of places and must be right (`L²:`); a sentence letter takes none (or `⁰`) and the UD none.
Every letter of the sentences needs a line, and no other letter may have one. A model the app shows ("Show one
model") is printed so that it can be pasted back: when the usual layout would be longer than the 4,000 characters
the box reads, ordered tuples are written compactly, `(012)`, and if even that is too long, or the model has more
than 4 members, the page says it cannot be typed into the box.

## Expansions
A student writes the members' numerals as names (`F0`, `L(01)`, `0=1`), which only the expansion entry accepts
(`parse(text, numerals=True)`); everywhere else a numeral is not a symbol of the language. An answer is correct
when it has no quantifier or variable left and has the same truth value as the app's expansion in every model of the
UD's size: each name letter denotes some member (all choices are tried), a numeral its own member, so `Fa` and `F1`
are one atomic part when `a` denotes 1, and an identity is true or false by what its sides denote. It is wrong only
with such a model; past the grading limits (12 atomic parts for one choice of denotations, and a cap on the whole
comparison) the app says it cannot grade the answer. The app's expansion is laid out as on the boards: each
instance bracketed, instances joined by ∧ (for ∀) or ∨ (for ∃), an expanded quantifier bracketed inside ∧, ∨ and ∼
and bare beside an arrow.
