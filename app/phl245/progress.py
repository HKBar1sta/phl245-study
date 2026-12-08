"""What the progress page shows, worked out from the store and the content (no user interface here).

Every figure is a count of what the store holds:
* a video counts when it is marked watched;
* a card is "seen" once it has been reviewed at least once (its row holds a review date, a repetition
  or a lapse: a row a backup brought in with none of these is not a review), and "due" when it has a row
  whose next review date is today or earlier;
* a quiz question, drill or tool problem is "tried" when it has at least one saved attempt and "right"
  when at least one saved attempt was correct. A drill answer the app could not verify is never saved
  (ui/unit.py RECORDED), so it counts as neither.
Only items that are in the installed content are counted, so an attempt saved for an item that a later
version removed, or for one of the user's own arguments on the Derivations or Models page, changes nothing
here. A Models problem is read from the kind of attempt its own check saves ("expansion" for an expansion
problem, "models" for the others). The trainers keep no list of items: their figures are all saved checks,
which include tables for the user's own arguments.
"""

from __future__ import annotations

import datetime as dt

UNITS = range(1, 10)
# The trainers that make their own questions: there is no fixed list to finish, so the page shows how
# many answers were right out of how many were given. (kind in the attempt table, name on the page)
TRAINERS = (("syntax", "Notation trainer"), ("table", "Truth tables"),
            ("property", "Truth-table properties"), ("tva", "Find a TVA"))
ID_LIMIT = 60                   # the pages save at most this much of a problem id (tests keep ids shorter)


def _tally(ids: list, attempts: dict, kinds: tuple) -> dict:
    """{'right', 'tried', 'total'} over the item ids, reading attempts of the given kinds."""
    tried = right = 0
    for item in ids:
        correct = total = 0
        for kind in kinds:
            c, n = attempts.get((kind, item), (0, 0))
            correct += c
            total += n
        tried += total > 0
        right += correct > 0
    return {"right": right, "tried": tried, "total": len(ids)}


def _add(a: dict, b: dict) -> dict:
    return {key: a[key] + b[key] for key in a}


def _reviewed(card: dict | None) -> bool:
    return bool(card) and (card.get("last") is not None or card.get("reps", 0) > 0
                           or card.get("lapses", 0) > 0)


def summary(store, videos: list, load_unit, derivations: list, models: list,
            on: dt.date | None = None) -> dict:
    """The whole page as plain data. `load_unit(n)` gives a unit's content or None."""
    watched = {vid for vid, row in store.videos().items() if row.get("watched")}
    attempts = store.attempt_items()
    known = store.cards()
    units = []
    for unit in [0, *UNITS]:
        mine = [v["id"] for v in videos if v["unit"] == unit]
        content = load_unit(unit) if unit else None
        row = {"unit": unit,
               "videos": {"watched": sum(1 for i in mine if i in watched), "total": len(mine)},
               "cards": None, "quiz": None, "drills": None}
        if content:
            ids = [c["id"] for c in content.get("cards", [])]
            if ids:
                due, _new = store.due_ids(ids, on)
                seen = sum(1 for i in ids if _reviewed(known.get(i)))
                row["cards"] = {"seen": seen, "due": len(due), "total": len(ids)}
            ids = [q["id"] for q in content.get("quiz", [])]
            if ids:
                row["quiz"] = _tally(ids, attempts, ("quiz",))
            ids = [d["id"] for d in content.get("drills", [])]
            if ids:
                row["drills"] = _tally(ids, attempts, ("drill",))
        if unit or mine:
            units.append(row)
    by_kind: dict = {}
    for (kind, _item), (correct, total) in attempts.items():
        c, n = by_kind.get(kind, (0, 0))
        by_kind[kind] = (c + correct, n + total)
    return {
        "videos": {"watched": sum(u["videos"]["watched"] for u in units),
                   "total": sum(u["videos"]["total"] for u in units)},
        "cards": {key: sum(u["cards"][key] for u in units if u["cards"])
                  for key in ("seen", "due", "total")},
        "units": units,
        "derivations": _tally([p["id"][:ID_LIMIT] for p in derivations], attempts, ("derivation",)),
        "models": _add(_tally([p["id"][:ID_LIMIT] for p in models if p.get("kind") == "expansion"],
                              attempts, ("expansion",)),
                       _tally([p["id"][:ID_LIMIT] for p in models if p.get("kind") != "expansion"],
                              attempts, ("models",))),
        "trainers": [{"kind": kind, "name": name, "right": by_kind.get(kind, (0, 0))[0],
                      "answers": by_kind.get(kind, (0, 0))[1]} for kind, name in TRAINERS],
    }


def unit_line(row: dict) -> str:
    """One unit as a line of text for the page."""
    parts = []
    v = row["videos"]
    if v["total"]:
        parts.append(f"Videos {v['watched']} of {v['total']}")
    c = row["cards"]
    if c:
        parts.append(f"Cards {c['seen']} of {c['total']} seen, {c['due']} due")
    for key, name in (("quiz", "Quiz"), ("drills", "Drills")):
        t = row[key]
        if t:
            parts.append(f"{name} {t['right']} of {t['total']} right")
    return " · ".join(parts) if parts else "Nothing to track"


def fraction(row: dict) -> float:
    """How much of a unit is done, 0 to 1: the mean of its parts (videos watched, cards seen, quiz
    questions right, drills right), each part counting the same. For the bar only."""
    parts = []
    if row["videos"]["total"]:
        parts.append(row["videos"]["watched"] / row["videos"]["total"])
    if row["cards"]:
        parts.append(row["cards"]["seen"] / row["cards"]["total"])
    for key in ("quiz", "drills"):
        if row[key]:
            parts.append(row[key]["right"] / row[key]["total"])
    return sum(parts) / len(parts) if parts else 0.0
