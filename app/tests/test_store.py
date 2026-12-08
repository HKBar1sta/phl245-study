import datetime as dt
import json
import os
import sqlite3
import tempfile
import unittest
from unittest import mock

from phl245 import store as store_module
from phl245.store import (MAX_BACKUP_BYTES, MAX_COUNT, MAX_EASE, MAX_INTERVAL, MAX_NOTE, MAX_PROOF,
                          CheckedBackup, ImportProblem, Store, TextTooLong, backup_text, parse_backup)


class StoreTests(unittest.TestCase):
    def setUp(self):
        self.s = Store(":memory:")

    def test_video_state(self):
        self.assertEqual(self.s.video("abc")["watched"], 0)
        self.s.set_watched("abc", True)
        self.s.set_note("abc", "see 04:26")
        v = self.s.video("abc")
        self.assertEqual((v["watched"], v["note"]), (1, "see 04:26"))
        self.s.set_watched("abc", False)
        self.assertEqual(self.s.video("abc")["note"], "see 04:26")      # the note survives

    def test_review_schedule(self):
        day = dt.date(2027, 1, 4)
        c = self.s.review("c1", "good", on=day)
        self.assertEqual(c["due"], "2027-01-05")
        c = self.s.review("c1", "good", on=dt.date(2027, 1, 5))
        self.assertEqual(c["due"], "2027-01-09")
        c = self.s.review("c1", "good", on=dt.date(2027, 1, 9))
        self.assertEqual(c["due"], "2027-01-19")                          # 4 days x ease 2.5
        c = self.s.review("c1", "again", on=dt.date(2027, 1, 19))
        self.assertEqual((c["due"], c["reps"], c["lapses"]), ("2027-01-19", 0, 1))
        due, new = self.s.due_ids(["c1", "c2"], on=dt.date(2027, 1, 19))
        self.assertEqual((due, new), (["c1"], ["c2"]))
        due, _ = self.s.due_ids(["c1"], on=dt.date(2027, 1, 18))
        self.assertEqual(due, [])

    def test_export_import_round_trip(self):
        self.s.set_watched("v1", True)
        self.s.set_note("v2", "ünïcode ∼ → note")
        self.s.review("c1", "easy", on=dt.date(2027, 1, 4))
        self.s.record_attempt("quiz", "u1-q1", 1, True)
        self.s.save_proof("p1", "1. Show P")
        text = self.s.export_json()
        other = Store(":memory:")
        other.set_watched("old", True)
        counts = other.import_json(text)
        self.assertEqual(counts, {"video": 2, "card": 1, "attempt": 1, "proof": 1})
        a, b = json.loads(text), other.export_data()
        for table in ("video", "card", "attempt", "proof"):
            self.assertEqual(a[table], b[table])
        self.assertNotIn("old", other.videos())

    def test_bad_import_changes_nothing(self):
        self.s.set_note("keep", "my note")
        good = json.loads(self.s.export_json())
        bad_files = ["not json", "[]", json.dumps({"app": "other", "schema": 1}),
                     json.dumps({**good, "schema": 99}),
                     json.dumps({**good, "video": [{"id": "x"}]}),
                     json.dumps({**good, "video": [{"id": 5, "watched": 1, "watched_at": None, "note": ""}]}),
                     json.dumps({**good, "card": [{"id": "c", "due": "soon", "interval": 1, "ease": 2.5,
                                                   "reps": 1, "lapses": 0, "last": None}]}),
                     json.dumps({**good, "video": good["video"] + good["video"]}),   # duplicate key
                     json.dumps({k: v for k, v in good.items() if k != "proof"})]
        for text in bad_files:
            with self.assertRaises(ImportProblem, msg=text[:60]):
                self.s.import_json(text)
            self.assertEqual(self.s.video("keep")["note"], "my note", text[:60])

    def test_attempt_summary(self):
        self.s.record_attempt("quiz", "a", 2, True)
        self.s.record_attempt("quiz", "b", 2, False)
        self.assertEqual(self.s.attempt_summary()[(2, "quiz")], (1, 2))


class Reviews(unittest.TestCase):
    def store(self):
        s = Store(":memory:")
        self.addCleanup(s.close)
        return s

    def test_interval_is_capped(self):
        # finding 9: eleven early "easy" grades overflowed the due date
        s = self.store()
        day = dt.date(2027, 1, 4)
        for _ in range(60):
            c = s.review("c", "easy", on=day)
        self.assertEqual(c["interval"], MAX_INTERVAL)
        self.assertEqual(c["due"], (day + dt.timedelta(days=3650)).isoformat())
        self.assertLessEqual(c["ease"], 5.0)
        self.assertEqual(s.review("c", "good", on=day)["interval"], MAX_INTERVAL)
        self.assertEqual(s.review("c", "hard", on=day)["interval"], MAX_INTERVAL)

    def test_own_export_always_imports(self):
        s = self.store()
        for _ in range(40):
            s.review("c", "easy", on=dt.date(2027, 1, 4))
        s.review("d", "again", on=dt.date(2027, 1, 4))
        self.store().import_json(s.export_json())

    def test_counts_stop_at_the_limit_the_import_accepts(self):
        # round 2, issue 1: reps and lapses past the import limit made the export unrestorable
        s = self.store()
        day = dt.date(2027, 1, 4)
        s.review("c", "easy", on=day)
        s.db.execute("UPDATE card SET reps=?, lapses=? WHERE id='c'", (MAX_COUNT - 1, MAX_COUNT - 1))
        c = s.review("c", "easy", on=day)
        self.assertEqual(c["reps"], MAX_COUNT)
        self.assertEqual(s.review("c", "easy", on=day)["reps"], MAX_COUNT)        # stays at the limit
        self.assertEqual(s.review("c", "hard", on=day)["reps"], MAX_COUNT)
        self.assertEqual(s.review("c", "good", on=day)["reps"], MAX_COUNT)
        s.db.execute("UPDATE card SET lapses=? WHERE id='c'", (MAX_COUNT,))
        c = s.review("c", "again", on=day)
        self.assertEqual((c["reps"], c["lapses"]), (0, MAX_COUNT))                # lapses stay at the limit
        s.db.execute("UPDATE card SET reps=? WHERE id='c'", (MAX_COUNT,))
        self.store().import_json(s.export_json())

    def test_many_reviews_and_largest_notes_export_and_import(self):
        s = self.store()
        day = dt.date(2027, 1, 4)
        for _ in range(100_001):                   # past the old import limit of 100000
            s.review("easy-card", "easy", on=day)
        for _ in range(100_001):
            s.review("again-card", "again", on=day)
        s.review("mixed", "good", on=day)
        # the longest notes the store accepts, for every video: with characters that take 4 bytes in
        # UTF-8 and with characters that JSON writes as 6-character escapes
        for n in range(106):
            s.set_note(f"v{n}", ("😀" if n % 2 else "\x01") * MAX_NOTE)
            s.set_watched(f"v{n}", True)
        # E4: proofs have their own, larger limit; still 20 of them, now of MAX_PROOF characters, half
        # of them with characters that JSON writes as 6-character escapes and 4-byte ones
        for n in range(20):
            s.save_proof(f"p{n}", ("\x01" if n % 2 else "😀") * MAX_PROOF)
        for n in range(300):
            s.record_attempt("quiz", f"u1-q{n}", 1, n % 2 == 0)
        text = s.export_json()
        self.assertLessEqual(len(text.encode("utf-8")), MAX_BACKUP_BYTES)
        self.assertEqual(s.card("easy-card")["reps"], 100_001)
        self.assertEqual(s.card("again-card")["lapses"], 100_001)
        other = self.store()
        counts = other.import_json(backup_text(text.encode("utf-8")))
        self.assertEqual(counts, {"video": 106, "card": 3, "attempt": 300, "proof": 20})
        a, b = json.loads(text), other.export_data()
        for table in ("video", "card", "attempt", "proof"):
            self.assertEqual(a[table], b[table])

    def test_note_and_proof_length_is_checked_when_saving(self):
        s = self.store()
        s.set_note("v", "x" * MAX_NOTE)
        s.save_proof("p", "y" * MAX_PROOF)
        for call, limit in ((lambda: s.set_note("v", "x" * (MAX_NOTE + 1)), MAX_NOTE),
                            (lambda: s.save_proof("p", "y" * (MAX_PROOF + 1)), MAX_PROOF)):
            with self.assertRaises(ValueError) as cm:
                call()
            self.assertIsInstance(cm.exception, TextTooLong)
            self.assertIn(f"{limit:,}", str(cm.exception))
            self.assertIn(f"{limit + 1:,}", str(cm.exception))
            self.assertIn("Nothing was saved", str(cm.exception))
        self.assertEqual((MAX_NOTE, MAX_PROOF), (20_000, 60_000))
        self.assertEqual(s.video("v")["note"], "x" * MAX_NOTE)               # the old text is kept
        self.assertEqual(s.proof("p"), "y" * MAX_PROOF)
        s.save_proof("q", "z" * (MAX_NOTE + 1))                              # E4: a proof may pass the note limit
        with self.assertRaises(TextTooLong):
            s.set_note("fresh", "z" * (MAX_NOTE + 1))
        self.assertEqual(s.video("fresh")["note"], "")                       # no row was made
        self.assertNotIn("fresh", s.videos())


class BackupValues(unittest.TestCase):
    CARD = {"id": "c", "due": "2026-12-07", "interval": 4.0, "ease": 2.5, "reps": 2, "lapses": 0,
            "last": "2026-12-03"}
    VIDEO = {"id": "v", "watched": 1, "watched_at": "2026-12-07T10:30:00", "note": "n"}
    ATTEMPT = {"kind": "quiz", "item_id": "q", "unit": 3, "correct": 1, "at": "2026-12-07T10:30:00"}
    PROOF = {"id": "p", "text": "1. P", "updated": "2026-12-07T10:30:00"}

    def store(self):
        s = Store(":memory:")
        self.addCleanup(s.close)
        return s

    def doc(self, **changes):
        base = {"app": "phl245-study", "schema": 1, "video": [dict(self.VIDEO)],
                "card": [dict(self.CARD)], "attempt": [dict(self.ATTEMPT)],
                "proof": [dict(self.PROOF)]}
        for table, (key, value) in changes.items():
            base[table][0][key] = value
        return base

    def rejected(self, **changes):
        s = self.store()
        s.set_note("keep", "mine")
        text = json.dumps(self.doc(**changes), allow_nan=True)
        with self.assertRaises(ImportProblem, msg=str(changes)):
            s.import_json(text)
        self.assertEqual(s.video("keep")["note"], "mine")           # nothing changed

    def test_good_document_is_accepted(self):
        s = self.store()
        self.assertEqual(s.import_json(json.dumps(self.doc())),
                         {"video": 1, "card": 1, "attempt": 1, "proof": 1})
        self.assertEqual(s.due_ids(["c"], on=dt.date(2026, 12, 7))[0], ["c"])

    def test_dates_must_be_canonical(self):
        # finding 11: "20261207" sorted wrongly in the due query
        for bad in ["20261207", "2026-W50-1", "2026-12-07T00:00:00", "7 Dec 2026", "2026-1-7", ""]:
            self.rejected(card=("due", bad))
        self.rejected(card=("last", "20261203"))
        for bad in ["2026-12-07", "20261207T103000", "2026-12-07 10:30:00", "yesterday", "2026-12-07T10:30"]:
            self.rejected(attempt=("at", bad))
        self.rejected(video=("watched_at", "2026-12-07"))
        self.rejected(proof=("updated", "20261207"))
        self.store().import_json(json.dumps(self.doc(card=("last", None))))
        self.store().import_json(json.dumps(self.doc(video=("watched_at", None))))

    def test_numbers_must_be_finite_and_in_range(self):
        # infinite, not-a-number and negative values are rejected ...
        for bad in [float("inf"), float("-inf"), float("nan"), -1, -0.5]:
            self.rejected(card=("interval", bad))
        for bad in [float("inf"), float("-inf"), float("nan"), -1, -0.01]:
            self.rejected(card=("ease", bad))
        for key in ("reps", "lapses"):
            self.rejected(card=(key, -1))
            self.rejected(card=(key, MAX_COUNT + 1))
            self.store().import_json(json.dumps(self.doc(card=(key, 100001))))   # past the old limit
            self.store().import_json(json.dumps(self.doc(card=(key, MAX_COUNT))))
        for good in (0, 3650, 3650.0):
            self.store().import_json(json.dumps(self.doc(card=("interval", good))))
        for good in (1.3, 5, 5.0):
            self.store().import_json(json.dumps(self.doc(card=("ease", good))))

    def test_interval_and_ease_outside_the_range_are_clamped(self):
        # round 2, issue 1: a pre-cap scheduler wrote an interval of 6329 days and the export could
        # not be restored
        for value, expected in [(3650.5, 3650.0), (6329, 3650.0), (1e300, 3650.0), (3650, 3650.0)]:
            s = self.store()
            s.import_json(json.dumps(self.doc(card=("interval", value))))
            self.assertEqual(s.card("c")["interval"], expected, value)
        for value, expected in [(0, 1.3), (1.0, 1.3), (1.29, 1.3), (5.01, 5.0), (40, 5.0), (1e300, 5.0),
                                (2.6, 2.6)]:
            s = self.store()
            s.import_json(json.dumps(self.doc(card=("ease", value))))
            self.assertEqual(s.card("c")["ease"], expected, value)
        doc = parse_backup(json.dumps(self.doc(card=("interval", 6329))))
        self.assertEqual(doc["card"][0]["interval"], MAX_INTERVAL)           # the checked document too
        s = self.store()
        s.import_json(json.dumps(self.doc(card=("interval", 4))))
        self.assertEqual(s.card("c")["interval"], 4)
        self.assertEqual(MAX_EASE, 5.0)

    def test_flags_and_unit(self):
        # finding 11: "correct": 7 counted as seven right answers
        for bad in [7, -1, 2]:
            self.rejected(attempt=("correct", bad))
            self.rejected(video=("watched", bad))
        for bad in [-1, 10, 99]:
            self.rejected(attempt=("unit", bad))
        for good in (0, 9):
            self.store().import_json(json.dumps(self.doc(attempt=("unit", good))))

    def test_integers_must_fit_sqlite(self):
        # finding 12: raised OverflowError during the write
        for big in (2 ** 63, 2 ** 70, -2 ** 63 - 1, 10 ** 30):
            self.rejected(card=("reps", big))
            self.rejected(attempt=("unit", big))
            self.rejected(card=("interval", big))

    def test_text_must_encode_and_be_short(self):
        # finding 12: a lone surrogate raised UnicodeEncodeError during the write
        for table, key in (("video", "note"), ("video", "id"), ("proof", "text"), ("card", "id"),
                           ("attempt", "kind"), ("attempt", "item_id"), ("proof", "updated")):
            self.rejected(**{table: (key, "bad \ud800 text")})
        s = self.store()
        raw = json.dumps(self.doc(video=("note", "x"))).replace('"note": "x"', '"note": "\\ud800"')
        with self.assertRaises(ImportProblem):
            s.import_json(raw)
        self.store().import_json(json.dumps(self.doc(proof=("text", "x" * MAX_PROOF))))
        self.rejected(proof=("text", "x" * (MAX_PROOF + 1)))
        self.store().import_json(json.dumps(self.doc(proof=("text", "x" * (MAX_NOTE + 1)))))   # E4: proofs have their own limit
        self.store().import_json(json.dumps(self.doc(video=("note", "😀" * MAX_NOTE))))
        self.rejected(video=("note", "x" * (MAX_NOTE + 1)))
        self.store().import_json(json.dumps(self.doc(video=("id", "x" * 100000))))   # other text
        self.rejected(video=("id", "x" * 100001))

    def test_write_failures_become_import_problems(self):
        # anything sqlite3 or the bindings raise during the write: nothing changes
        s = self.store()
        s.set_note("keep", "mine")
        dup = self.doc()
        dup["video"].append(dict(self.VIDEO))                          # duplicate primary key
        with self.assertRaises(ImportProblem):
            s.import_json(json.dumps(dup))
        self.assertEqual(s.video("keep")["note"], "mine")

        class Boom:
            """A connection whose inserts fail the way a binding failure does."""
            def __init__(self, db):
                self.db = db

            def __enter__(self):
                return self.db.__enter__()

            def __exit__(self, *exc):
                return self.db.__exit__(*exc)

            def execute(self, sql, *a):
                return self.db.execute(sql, *a)

            def close(self):
                self.db.close()

            def executemany(self, sql, rows):
                list(rows)
                raise OverflowError("Python int too large to convert to SQLite INTEGER")

        s.db = Boom(s.db)
        with self.assertRaises(ImportProblem):
            s.import_json(json.dumps(self.doc()))
        self.assertEqual(s.db.db.execute("SELECT note FROM video WHERE id='keep'").fetchone()[0], "mine")

    def test_deeply_nested_and_oversized_files(self):
        # finding 14: one function serves the preview and the restore
        with self.assertRaises(ImportProblem):
            parse_backup("[" * 200000)
        with self.assertRaises(ImportProblem):
            self.store().import_json('{"a":' * 100000)
        with self.assertRaises(ImportProblem):
            backup_text(b" " * (MAX_BACKUP_BYTES + 1))
        with self.assertRaises(ImportProblem):
            backup_text(b"\xff\xfe not utf-8")
        self.assertEqual(backup_text('{"x": "é"}'.encode("utf-8")), '{"x": "é"}')
        doc = parse_backup(json.dumps(self.doc()))
        self.assertEqual(doc["card"][0]["id"], "c")
        with self.assertRaises(ImportProblem):
            parse_backup(json.dumps({"app": "other"}))

    def test_a_checked_document_is_restored_without_parsing_again(self):
        # round 2, finding 14: parse and check once, then hand that document to the restore
        s = self.store()
        s.set_note("keep", "mine")
        doc = parse_backup(json.dumps(self.doc()))
        self.assertIsInstance(doc, CheckedBackup)
        counts = s.import_document(doc)
        self.assertEqual(counts, {"video": 1, "card": 1, "attempt": 1, "proof": 1})
        self.assertEqual(s.card("c")["reps"], 2)
        self.assertNotIn("keep", s.videos())
        for unchecked in (json.loads(json.dumps(self.doc())), "text", None):
            with self.assertRaises(TypeError):
                s.import_document(unchecked)


class DateChange(unittest.TestCase):
    def test_a_page_redraws_when_the_local_date_differs_from_its_last_draw(self):
        # round 2, issue 6: Today kept showing zero due after the date moved on with nothing written
        s = Store(":memory:")
        self.addCleanup(s.close)
        day = dt.date(2026, 12, 7)
        with mock.patch.object(store_module, "today", return_value=day):
            self.assertTrue(store_module.date_changed(None))               # never drawn
            self.assertFalse(store_module.date_changed(day))
            s.review("c", "easy", on=day)                                  # due in 3 days
            self.assertEqual(s.due_ids(["c"])[0], [])
        later = dt.date(2026, 12, 11)
        with mock.patch.object(store_module, "today", return_value=later):
            self.assertTrue(store_module.date_changed(day))                # the date moved on
            self.assertEqual(s.due_ids(["c"])[0], ["c"])                   # and the count changed
            self.assertFalse(store_module.date_changed(later))


class ExportSnapshot(unittest.TestCase):
    def test_export_reads_one_snapshot(self):
        # finding 13: a write that lands between the table reads must not show up in the export
        with tempfile.TemporaryDirectory() as folder:
            path = os.path.join(folder, "s.sqlite")
            s = Store(path)
            s.set_watched("v1", True)
            s.review("c1", "good", on=dt.date(2027, 1, 4))
            writer = sqlite3.connect(path, timeout=0)
            outcome = []

            class Spy:
                """Runs a competing write after the first table has been read."""
                def __init__(self, db):
                    self.db, self.reads = db, 0

                def __getattr__(self, name):
                    return getattr(self.db, name)

                def execute(self, sql, *a):
                    result = self.db.execute(sql, *a)
                    if sql.startswith("SELECT"):
                        self.reads += 1
                        if self.reads == 1:
                            try:
                                writer.execute("DELETE FROM card")
                                writer.commit()
                                outcome.append("written")
                            except sqlite3.OperationalError:
                                outcome.append("blocked")
                                writer.rollback()
                    return result

            s.db = Spy(s.db)
            doc = s.export_data()
            self.assertEqual(outcome, ["blocked"])
            self.assertEqual([c["id"] for c in doc["card"]], ["c1"])
            self.assertFalse(s.db.in_transaction)                      # the read transaction ended
            writer.execute("DELETE FROM card")                         # and no longer blocks writers
            writer.commit()
            writer.close()
            s.db.db.close()


if __name__ == "__main__":
    unittest.main()
