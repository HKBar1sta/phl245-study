"""The saved form of a derivation draft (no GTK, so that it can be unit-tested).

A draft is a list of rows, each a (sentence, justification) pair of the text exactly as typed. Three
forms can be in the store:
    {"format": 2, "rows": [[sentence, justification], ...]}    what this version writes
    [[sentence, justification], ...]                           what the previous version wrote
    one row per line, a tab between the two fields             the oldest form
JSON writes a tab or a newline inside a field as an escape, so the text of the first two forms never
holds a literal tab. A text with a literal tab is therefore the oldest form, whatever else it looks
like, and a text that is none of the forms comes back as rows of the oldest kind, so that nothing a
student typed is lost.
"""

from __future__ import annotations

import json

FORMAT = 2


def pack(rows: list[tuple[str, str]]) -> str:
    """The saved text of a draft; the rows are kept exactly as typed."""
    return json.dumps({"format": FORMAT, "rows": [[f, j] for f, j in rows]}, ensure_ascii=False)


def _rows(data) -> list[tuple[str, str]] | None:
    if isinstance(data, list) and all(isinstance(r, list) and len(r) == 2
                                      and all(isinstance(x, str) for x in r) for r in data):
        return [(f, j) for f, j in data]
    return None


def unpack(text: str) -> list[tuple[str, str]]:
    """The rows of a saved draft, whichever form it is in."""
    if not text:
        return []
    if "\t" not in text:
        try:
            data = json.loads(text)
        except (ValueError, RecursionError):
            data = None
        if isinstance(data, dict) and data.get("format") == FORMAT:
            rows = _rows(data.get("rows"))
        else:
            rows = _rows(data)
        if rows is not None:
            return rows
    rows = []
    for line in text.split("\n"):
        f, _, j = line.partition("\t")
        rows.append((f, j))
    return rows
