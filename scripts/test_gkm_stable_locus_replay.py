"""Replay labelled native cotangent rows outside Sage and reject a corrupted lower term."""

import copy
import json
from pathlib import Path
import unittest

from gkm_stable_locus_replay import read, replay, validate


ARCHIVE = Path(__file__).resolve().parents[1] / "environments/gkm-stable-rational-loci"


class StableLocusReplay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.request = (ARCHIVE / "chain-request.json").read_bytes()
        cls.report = (ARCHIVE / "chain.json").read_bytes()

    def test_live_export_replays_offline(self):
        checked = replay(self.request, self.report)
        self.assertEqual(checked["status"], "kernel_checked")
        self.assertIn("realize_rawClass", checked["theorems"])

    def test_request_and_ordered_flags(self):
        request, packet = read(self.request), read(self.report)
        for mutate in ("class", "flags", "euler"):
            with self.subTest(mutate=mutate):
                altered = copy.deepcopy(packet)
                if mutate == "class":
                    altered["request"]["class"] = [1, 0, 2]
                elif mutate == "flags":
                    altered["nodes"][0].reverse()
                else:
                    altered["factors"]["vertex_eulers"].reverse()
                with self.assertRaises(ValueError):
                    validate(request, altered)

    def test_missing_non_top_row_is_rejected(self):
        packet = read(self.report)
        omitted = packet["terms"].pop(0)
        self.assertLess(omitted["codimension"], 3)
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            replay(self.request, json.dumps(packet).encode())

    def test_non_top_coefficient_is_checked(self):
        # This row does not enter the native top integral. Editing just its numerator
        # must still invalidate the output, despite the unchanged scalar and support.
        packet = read(self.report)
        lower = packet["terms"][0]
        self.assertLess(lower["codimension"], 3)
        lower["coefficient"]["numerator"][0][1][0] += 1
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            replay(self.request, json.dumps(packet).encode())


if __name__ == "__main__":
    unittest.main()
