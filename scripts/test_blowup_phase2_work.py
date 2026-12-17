"""Regression tests for the two frozen, ordered blowup assignments."""
import json
import lzma
import unittest
from unittest.mock import patch

import blowup_phase2_work as work
import blowup_transcript as transcript
from genus_two_few_marking_requests import requests_for


class PhaseTwoWork(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.open = work.checkpoint()

    def test_disjoint_and_dimension_compatible(self):
        for tag, total, accepted in (("X1", 656, 472), ("X2", 4495, 1381)):
            domain = {(tag, b, tuple(zip(a, k))) for b, k, a in requests_for(tag)}
            active = list(self.open[tag].values())
            self.assertEqual(len(domain), total)
            self.assertEqual(len(active), len(set(active)))
            self.assertTrue(set(active) <= domain)
            self.assertEqual(len(domain) - len(active), accepted)
        self.assertTrue(set(self.open["X1"].values()).isdisjoint(self.open["X2"].values()))

    def test_surface_local_indices_and_reversals(self):
        self.assertEqual(self.open["X1"][0], ("X1", (0, 2), (("unit", 2), ("unit", 5))))
        self.assertNotIn(0, self.open["X2"])
        self.assertNotIn(110, self.open["X1"])
        for tag, left, right in (("X1", 0, 3), ("X2", 7, 9)):
            t, b, marks = self.open[tag][left]
            self.assertEqual(self.open[tag][right], (t, b, marks[::-1]))
        for i in (317, 318, 1219, 1230, 1599, 1603):
            self.assertNotIn(i, self.open["X2"])

    def test_verified_bundles(self):
        before = work.checkpoint(corpus=True)
        for tag, total in (("X1", 45), ("X2", 44)):
            entries = list(work.completed(tag))
            rows = {r["original_open_index"]: r for r in entries}
            self.assertEqual(len(entries), total)
            self.assertEqual(rows.keys(), before[tag].keys() - self.open[tag].keys())
            for i, r in rows.items():
                q = r["query"]
                self.assertEqual(q["genus"], 2)
                self.assertEqual((q["target"], tuple(q["class"]), tuple(map(tuple, q["insertions"]))),
                                 before[tag][i])
            if tag == "X1":
                self.assertEqual(rows[75]["ordinary_rational"], [-7, 480])
                self.assertEqual(rows[100]["ordinary_rational"], [-7, 480])
            else:
                self.assertEqual(rows[0]["ordinary_rational"], [-431, 51840])
                self.assertEqual(rows[6]["ordinary_rational"], [-431, 17280])
                self.assertEqual(rows[41]["ordinary_rational"], [7, 288])
                self.assertEqual(rows[45]["ordinary_rational"], [7, 288])

    def test_reject_partial_or_rebound_transcript(self):
        path = transcript.RECORDS / "bl2-triple.json.xz"
        raw = lzma.decompress(path.read_bytes())
        original = work.checkpoint(corpus=True)["X2"]
        with self.assertRaisesRegex(ValueError, "Incorrect ordered request"):
            transcript.inspect("bl2-triple", raw, {**original, 5: original[11]})
        data = json.loads(raw)
        data["logs"]["marked.Uses50"] = ""
        with self.assertRaisesRegex(ValueError, "diagnostics"):
            transcript.inspect("bl2-triple", transcript.canonical(data), original)
        del data["logs"]["marked.Uses50"]
        with self.assertRaisesRegex(ValueError, "Missing or reordered"):
            transcript.inspect("bl2-triple", transcript.canonical(data), original)
        with self.assertRaisesRegex(ValueError, "Unexpected transcript"):
            transcript.archived("bl2-triple", "0" * 64, original)

    def test_swapped_ruling_binding(self):
        with patch.dict(work.RULINGS, {1219: 246, 1230: 214}):
            with self.assertRaisesRegex(ValueError, "misbound"):
                work.checkpoint()

    def test_changed_intervals(self):
        archive = json.loads((work.ENV / "genus-two-few-markings-requests.json").read_bytes())
        target, = (t for t in archive["targets"] if t["target"] == "X1")
        requests = list(map(work.key, target["requests"]))
        ranges = json.loads((work.BASE / "covered.json").read_bytes())["X1"]
        self.assertEqual(len(work.base_rows("X1", requests, ranges)), 417)
        for bad in (ranges[1:], [ranges[0], *ranges], [[-1, 2]], [[0, len(requests)]]):
            with self.assertRaises(ValueError):
                work.base_rows("X1", requests, bad)

    def test_empty_and_incomplete_reports(self):
        for text in ("", "X1 2 0 1 unit 4", "error: missing imports"):
            with self.assertRaises(ValueError):
                work.check_export(text, {})


if __name__ == "__main__":
    unittest.main()
