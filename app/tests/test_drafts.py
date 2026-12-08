"""The saved form of a derivation draft (E3 and E5 of the second-round review)."""

import json
import unittest

from phl245.drafts import pack, unpack
from phl245.store import MAX_PROOF, Store


class PackUnpack(unittest.TestCase):
    def test_round_trip_keeps_the_rows_as_typed(self):
        rows = [("  Show Q  ", ""), ("", ""), ("Q", " pr1 pr2 mp dd "), ("", ""), ("", "")]
        self.assertEqual(unpack(pack(rows)), rows)           # blank rows and spaces survive
        for odd in ([("a\tb", "c\nd")], [("[]", "")], [('"', "\\")], [("∼P→Q", "")], [("", "")]):
            self.assertEqual(unpack(pack(odd)), odd)

    def test_new_drafts_are_marked_and_hold_no_tab(self):
        text = pack([("a\tb", "c\nd"), ("Q", "pr1")])
        self.assertEqual(json.loads(text), {"format": 2, "rows": [["a\tb", "c\nd"], ["Q", "pr1"]]})
        self.assertNotIn("\t", text)
        self.assertNotIn("\n", text)

    def test_empty(self):
        self.assertEqual(unpack(""), [])
        self.assertEqual(unpack(pack([])), [])

    def test_the_previous_unmarked_json_list_is_read(self):
        old = json.dumps([["Show Q", ""], ["Q", "pr1 pr2 mp dd"]], ensure_ascii=False)
        self.assertEqual(unpack(old), [("Show Q", ""), ("Q", "pr1 pr2 mp dd")])
        self.assertEqual(unpack(json.dumps([["a\tb", "c\nd"]])), [("a\tb", "c\nd")])

    def test_legacy_tab_separated_text_is_read(self):
        self.assertEqual(unpack("Show Q\t\nQ\tpr1 pr2 mp dd"), [("Show Q", ""), ("Q", "pr1 pr2 mp dd")])
        self.assertEqual(unpack("[P]\tpr1"), [("[P]", "pr1")])

    def test_a_legacy_row_that_looks_like_json_stays_a_row(self):
        # review E5: "[]" and a tab is a legacy row, not a JSON list with no rows
        self.assertEqual(unpack("[]\t"), [("[]", "")])
        self.assertEqual(unpack('[["a", "b"]]\tpr1'), [('[["a", "b"]]', "pr1")])
        self.assertEqual(unpack('{"format": 2, "rows": []}\t'), [('{"format": 2, "rows": []}', "")])
        self.assertEqual(unpack('Show Q\t\n[["a","b"]]\tpr1'), [("Show Q", ""), ('[["a","b"]]', "pr1")])

    def test_anything_else_comes_back_verbatim(self):
        for text in ('{"format": 3, "rows": [["a", "b"]]}', '{"format": 2, "rows": [["a"]]}',
                     '{"format": 2, "rows": "x"}', '{"rows": [["a", "b"]]}', '[["a", "b", "c"]]',
                     '[["a", 1]]', '[1, 2]', '{"format": 2', "Show Q", "[", '{"format"'):
            with self.subTest(text=text):
                self.assertEqual(unpack(text), [(text, "")])
        self.assertEqual(unpack("a\nb"), [("a", ""), ("b", "")])

    def test_deeply_nested_text_does_not_raise(self):
        self.assertEqual(unpack("[" * 100_000), [("[" * 100_000, "")])

    def test_a_draft_that_loads_can_be_saved_again(self):
        # review E4: a legacy draft of the old limit (20,000 characters), with JSON's overhead on top
        legacy = "\n".join(["∼" * 170 + "P\tpr1"] * 110 + ["Show Q\t"])
        self.assertLessEqual(len(legacy), 20_000)
        rows = unpack(legacy)
        self.assertLessEqual(len(pack(rows)), MAX_PROOF)
        s = Store(":memory:")
        s.save_proof("p", pack(rows))
        self.assertEqual(unpack(s.proof("p")), rows)


if __name__ == "__main__":
    unittest.main()
