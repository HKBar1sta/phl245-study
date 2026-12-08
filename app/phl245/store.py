"""Everything the app remembers: watched videos, notes, flashcard schedule, attempts, saved proofs.

One SQLite file in the app's data folder. Export and import use a single JSON document with a schema
version; an import is checked in full before anything is written, and is applied in one transaction,
so a bad file leaves the existing data untouched.
"""

from __future__ import annotations

import datetime as dt
import json
import math
import sqlite3

SCHEMA = 1
MAX_INTERVAL = 3650.0          # days: the longest gap a flashcard review can schedule
MAX_EASE = 5.0
MAX_BACKUP_BYTES = 20 * 1024 * 1024
MAX_TEXT = 100_000             # longest other text field (ids and the like) accepted from a backup
MAX_NOTE = 20_000              # longest note, in characters: saved and imported alike
MAX_PROOF = 60_000             # longest saved proof draft: room for the JSON the editor writes round the rows
MAX_COUNT = 10 ** 9            # largest review or lapse count the store keeps or a backup may hold
MIN_EASE = 1.3
INT64 = (-2 ** 63, 2 ** 63 - 1)
APP_TAG = "phl245-study"

_TABLES = {
    "video": ("id", "watched", "watched_at", "note"),
    "card": ("id", "due", "interval", "ease", "reps", "lapses", "last"),
    "attempt": ("kind", "item_id", "unit", "correct", "at"),
    "proof": ("id", "text", "updated"),
}

_DDL = """
CREATE TABLE IF NOT EXISTS meta (key TEXT PRIMARY KEY, value TEXT);
CREATE TABLE IF NOT EXISTS video (id TEXT PRIMARY KEY, watched INTEGER NOT NULL DEFAULT 0,
    watched_at TEXT, note TEXT NOT NULL DEFAULT '');
CREATE TABLE IF NOT EXISTS card (id TEXT PRIMARY KEY, due TEXT NOT NULL, interval REAL NOT NULL,
    ease REAL NOT NULL, reps INTEGER NOT NULL, lapses INTEGER NOT NULL, last TEXT);
CREATE TABLE IF NOT EXISTS attempt (n INTEGER PRIMARY KEY AUTOINCREMENT, kind TEXT NOT NULL,
    item_id TEXT NOT NULL, unit INTEGER NOT NULL, correct INTEGER NOT NULL, at TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS proof (id TEXT PRIMARY KEY, text TEXT NOT NULL, updated TEXT NOT NULL);
"""


class ImportProblem(ValueError):
    pass


class TextTooLong(ValueError):
    """A note or proof text is longer than its limit (MAX_NOTE, MAX_PROOF), so it was not saved."""


class CheckedBackup(dict):
    """A backup document that parse_backup has parsed, checked and normalised."""


def _check_length(what: str, text: str, limit: int = MAX_NOTE) -> None:
    if len(text) > limit:
        raise TextTooLong(f"The {what} is too long: {len(text):,} characters, and the limit is "
                          f"{limit:,}. Nothing was saved.")


def today() -> dt.date:
    return dt.date.today()


def date_changed(since: dt.date | None) -> bool:
    """Has the local date changed since `since` (None: never)? Due counts depend on the date, so a
    page that shows them must redraw when this is true, even though nothing was written."""
    return since != today()


def now_iso() -> str:
    return dt.datetime.now().replace(microsecond=0).isoformat()


class Store:
    def __init__(self, path: str):
        self.db = sqlite3.connect(path)
        self.db.row_factory = sqlite3.Row
        self.db.executescript(_DDL)
        self.db.execute("INSERT OR IGNORE INTO meta VALUES ('schema', ?)", (str(SCHEMA),))
        self.db.commit()

    def close(self) -> None:
        self.db.close()

    # ------------------------------------------------------------------ videos
    def video(self, vid: str) -> dict:
        row = self.db.execute("SELECT * FROM video WHERE id=?", (vid,)).fetchone()
        return dict(row) if row else {"id": vid, "watched": 0, "watched_at": None, "note": ""}

    def videos(self) -> dict[str, dict]:
        return {r["id"]: dict(r) for r in self.db.execute("SELECT * FROM video")}

    def set_watched(self, vid: str, watched: bool) -> None:
        self.db.execute(
            "INSERT INTO video (id, watched, watched_at) VALUES (?,?,?) "
            "ON CONFLICT(id) DO UPDATE SET watched=excluded.watched, watched_at=excluded.watched_at",
            (vid, int(watched), now_iso() if watched else None))
        self.db.commit()

    def set_note(self, vid: str, note: str) -> None:
        _check_length("note", note)
        self.db.execute(
            "INSERT INTO video (id, note) VALUES (?,?) ON CONFLICT(id) DO UPDATE SET note=excluded.note",
            (vid, note))
        self.db.commit()

    # ------------------------------------------------------------------- cards
    def card(self, cid: str) -> dict | None:
        row = self.db.execute("SELECT * FROM card WHERE id=?", (cid,)).fetchone()
        return dict(row) if row else None

    def cards(self) -> dict[str, dict]:
        return {r["id"]: dict(r) for r in self.db.execute("SELECT * FROM card")}

    def review(self, cid: str, grade: str, on: dt.date | None = None) -> dict:
        """Record a review. grade is 'again', 'hard', 'good' or 'easy'.

        A plain SM-2 style schedule: a card answered 'again' comes back the same day; otherwise the
        gap grows by the card's ease factor, which itself moves with the grades.
        """
        if grade not in ("again", "hard", "good", "easy"):
            raise ValueError(grade)
        on = on or today()
        c = self.card(cid) or {"id": cid, "interval": 0.0, "ease": 2.5, "reps": 0, "lapses": 0}
        interval, ease, reps, lapses = c["interval"], c["ease"], c["reps"], c["lapses"]
        if grade == "again":
            reps, lapses, interval = 0, min(MAX_COUNT, lapses + 1), 0.0
            ease = max(MIN_EASE, ease - 0.2)
        else:
            if reps == 0:
                interval = {"hard": 1.0, "good": 1.0, "easy": 3.0}[grade]
            elif reps == 1:
                interval = {"hard": 2.0, "good": 4.0, "easy": 6.0}[grade]
            else:
                factor = {"hard": 1.2, "good": ease, "easy": ease * 1.3}[grade]
                interval = max(interval + 1.0, round(interval * factor))
            interval = min(MAX_INTERVAL, interval)
            ease = min(MAX_EASE, max(MIN_EASE, ease + {"hard": -0.15, "good": 0.0, "easy": 0.15}[grade]))
            reps = min(MAX_COUNT, reps + 1)
        due = on + dt.timedelta(days=int(interval))
        self.db.execute(
            "INSERT INTO card (id, due, interval, ease, reps, lapses, last) VALUES (?,?,?,?,?,?,?) "
            "ON CONFLICT(id) DO UPDATE SET due=excluded.due, interval=excluded.interval, "
            "ease=excluded.ease, reps=excluded.reps, lapses=excluded.lapses, last=excluded.last",
            (cid, due.isoformat(), interval, ease, reps, lapses, on.isoformat()))
        self.db.commit()
        return self.card(cid)

    def due_ids(self, ids: list[str], on: dt.date | None = None) -> tuple[list[str], list[str]]:
        """Split card ids into (due for review today, never seen)."""
        on = (on or today()).isoformat()
        known = self.cards()
        due = [i for i in ids if i in known and known[i]["due"] <= on]
        new = [i for i in ids if i not in known]
        return due, new

    # ---------------------------------------------------------------- attempts
    def record_attempt(self, kind: str, item_id: str, unit: int, correct: bool) -> None:
        self.db.execute("INSERT INTO attempt (kind, item_id, unit, correct, at) VALUES (?,?,?,?,?)",
                        (kind, item_id, unit, int(correct), now_iso()))
        self.db.commit()

    def attempt_summary(self) -> dict[tuple[int, str], tuple[int, int]]:
        """{(unit, kind): (correct, total)}"""
        out = {}
        for r in self.db.execute("SELECT unit, kind, SUM(correct) c, COUNT(*) n FROM attempt "
                                 "GROUP BY unit, kind"):
            out[(r["unit"], r["kind"])] = (r["c"], r["n"])
        return out

    def attempt_items(self) -> dict[tuple[str, str], tuple[int, int]]:
        """{(kind, item id): (correct, total)}: the saved attempts for each item."""
        out = {}
        for r in self.db.execute("SELECT kind, item_id, SUM(correct) c, COUNT(*) n FROM attempt "
                                 "GROUP BY kind, item_id"):
            out[(r["kind"], r["item_id"])] = (r["c"], r["n"])
        return out

    # ------------------------------------------------------------------ proofs
    def proof(self, pid: str) -> str:
        row = self.db.execute("SELECT text FROM proof WHERE id=?", (pid,)).fetchone()
        return row["text"] if row else ""

    def save_proof(self, pid: str, text: str) -> None:
        _check_length("proof", text, MAX_PROOF)
        self.db.execute(
            "INSERT INTO proof (id, text, updated) VALUES (?,?,?) "
            "ON CONFLICT(id) DO UPDATE SET text=excluded.text, updated=excluded.updated",
            (pid, text, now_iso()))
        self.db.commit()

    # ---------------------------------------------------------- export / import
    def export_data(self) -> dict:
        doc = {"app": APP_TAG, "schema": SCHEMA, "exported_at": now_iso()}
        began = not self.db.in_transaction
        if began:
            self.db.execute("BEGIN")             # one read transaction: every table from one state
        try:
            for table, cols in _TABLES.items():
                rows = self.db.execute(f"SELECT {', '.join(cols)} FROM {table}").fetchall()
                doc[table] = [dict(r) for r in rows]
        finally:
            if began:
                self.db.rollback()               # nothing was written; this just ends the read
        return doc

    def export_json(self) -> str:
        return json.dumps(self.export_data(), indent=1, ensure_ascii=False)

    @staticmethod
    def check_import(doc) -> None:
        """Raise ImportProblem unless doc is a complete, well-typed export of this schema whose
        values are safe to store: dates in canonical ISO form, numbers finite and in range, flags
        0 or 1, integers within SQLite's 64-bit range, text encodable as UTF-8 and not huge. A card's
        interval and ease may lie outside their range (older versions allowed that) as long as they
        are finite and not negative; parse_backup brings them into range."""
        if not isinstance(doc, dict) or doc.get("app") != APP_TAG:
            raise ImportProblem("This is not a PHL245 Study backup file.")
        if doc.get("schema") != SCHEMA:
            raise ImportProblem(f"The backup is version {doc.get('schema')!r}; this app reads "
                                f"version {SCHEMA}.")
        types = {
            "video": {"id": str, "watched": int, "watched_at": (str, type(None)), "note": str},
            "card": {"id": str, "due": str, "interval": (int, float), "ease": (int, float),
                     "reps": int, "lapses": int, "last": (str, type(None))},
            "attempt": {"kind": str, "item_id": str, "unit": int, "correct": int, "at": str},
            "proof": {"id": str, "text": str, "updated": str},
        }
        # inclusive bounds for numbers; dates are 'day' (YYYY-MM-DD) or 'time' (full ISO date-time)
        bounds = {("video", "watched"): (0, 1), ("card", "interval"): (0, math.inf),
                  ("card", "ease"): (0, math.inf), ("card", "reps"): (0, MAX_COUNT),
                  ("card", "lapses"): (0, MAX_COUNT), ("attempt", "unit"): (0, 9),
                  ("attempt", "correct"): (0, 1)}
        text_limits = {("video", "note"): MAX_NOTE, ("proof", "text"): MAX_PROOF}
        dates = {("video", "watched_at"): "time", ("card", "due"): "day", ("card", "last"): "day",
                 ("attempt", "at"): "time", ("proof", "updated"): "time"}
        for table, spec in types.items():
            rows = doc.get(table)
            if not isinstance(rows, list):
                raise ImportProblem(f"The backup has no '{table}' list.")
            for n, row in enumerate(rows):
                where = f"Entry {n + 1} of '{table}'"
                if not isinstance(row, dict) or set(row) != set(spec):
                    raise ImportProblem(f"{where} has the wrong fields.")
                for key, kind in spec.items():
                    value = row[key]
                    if isinstance(value, bool) or not isinstance(value, kind):
                        raise ImportProblem(f"{where}: '{key}' has the wrong type.")
                    if isinstance(value, int) and not INT64[0] <= value <= INT64[1]:
                        raise ImportProblem(f"{where}: '{key}' is too large to store.")
                    if isinstance(value, str):
                        limit = text_limits.get((table, key), MAX_TEXT)
                        if len(value) > limit:
                            raise ImportProblem(f"{where}: '{key}' is longer than {limit} characters.")
                        try:
                            value.encode("utf-8")
                        except UnicodeEncodeError:
                            raise ImportProblem(f"{where}: '{key}' is not valid text.") from None
                    if (table, key) in bounds:
                        low, high = bounds[(table, key)]
                        if not (math.isfinite(value) and low <= value <= high):
                            if high == math.inf:
                                raise ImportProblem(f"{where}: '{key}' must be a finite number, "
                                                    "not less than 0.")
                            raise ImportProblem(f"{where}: '{key}' must be a number from {low} to {high}.")
                    if (table, key) in dates and value is not None and not _canonical(
                            value, dates[(table, key)]):
                        raise ImportProblem(f"{where}: '{key}' is not a date in ISO form "
                                            f"({'YYYY-MM-DD' if dates[(table, key)] == 'day' else 'YYYY-MM-DDTHH:MM:SS'}).")

    def import_json(self, text: str) -> dict[str, int]:
        """Replace all data with the backup. Returns the number of rows read per table."""
        return self.import_document(parse_backup(text))

    def import_document(self, doc: CheckedBackup) -> dict[str, int]:
        """Replace all data with a backup that parse_backup has already checked, so the app can check
        a file once, ask the user, and then restore that same document. Returns the number of rows
        per table."""
        if not isinstance(doc, CheckedBackup):
            raise TypeError("import_document takes the result of parse_backup")
        try:
            with self.db:                      # one transaction: all or nothing
                for table, cols in _TABLES.items():
                    self.db.execute(f"DELETE FROM {table}")
                    marks = ", ".join("?" for _ in cols)
                    self.db.executemany(
                        f"INSERT INTO {table} ({', '.join(cols)}) VALUES ({marks})",
                        [tuple(row[c] for c in cols) for row in doc[table]])
        except (sqlite3.Error, OverflowError, UnicodeError) as err:
            raise ImportProblem(f"The backup could not be applied ({err}); nothing was changed.") from None
        return {table: len(doc[table]) for table in _TABLES}


def _canonical(text: str, kind: str) -> bool:
    """Is text exactly what date.isoformat() (kind 'day') or datetime.isoformat() ('time') writes?"""
    try:
        if kind == "day":
            return dt.date.fromisoformat(text).isoformat() == text
        return dt.datetime.fromisoformat(text).isoformat() == text
    except ValueError:
        return False


def backup_text(data: bytes) -> str:
    """The text of a backup file's bytes. Raises ImportProblem if it is too big or not UTF-8."""
    if len(data) > MAX_BACKUP_BYTES:
        raise ImportProblem(f"The file is larger than {MAX_BACKUP_BYTES // (1024 * 1024)} MB, "
                            "so it cannot be a backup from this app.")
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError:
        raise ImportProblem("The file is not text in UTF-8, so it is not a backup.") from None


def parse_backup(text: str) -> CheckedBackup:
    """Parse, fully check and normalise a backup: the one function behind both the check before the
    user confirms and the restore itself (Store.import_document takes its result). A card's interval
    and ease that lie outside their range are brought into it. Raises ImportProblem."""
    try:
        doc = json.loads(text)
    except (ValueError, RecursionError):
        raise ImportProblem("The file is not valid JSON.") from None
    Store.check_import(doc)
    for row in doc["card"]:
        row["interval"] = min(MAX_INTERVAL, max(0.0, row["interval"]))
        row["ease"] = min(MAX_EASE, max(MIN_EASE, row["ease"]))
    return CheckedBackup(doc)
