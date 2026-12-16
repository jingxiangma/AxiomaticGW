"""Verify support classifications and replay the full native labelled enumeration."""
import copy
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from export_gkm_inputs import digest
import gkm_locus_inventory as inventory


FIXTURE = inventory.FRAME.parent / "gkm-locus-inventory/strict-line"


class LocusInventory(unittest.TestCase):
    def setUp(self):
        self.query = json.loads((FIXTURE / "query.json").read_bytes())
        self.held = json.loads((FIXTURE / "inventory.json").read_bytes())

    def test_entire_labelled_support(self):
        self.assertEqual(self.held["native_count"], 16)
        self.assertEqual(self.held["counts"], {"supported_candidate": 1, "zero_insertion": 15,
                                              "uncovered": 0, "zero_vertex_degree": 0})
        self.assertTrue(self.held["complete_relative_to_native_enumeration"])
        assignments = set()
        for row in self.held["loci"]:
            request = row["request"]
            self.assertEqual(row["id"], digest({k: request[k] for k in ("target", "edges", "vertices")}))
            self.assertEqual(request["edges"], [[0, 1, 1]])
            left, right = request["vertices"]
            self.assertEqual((left["image"], right["image"]), (2, 3))
            assignments.add(tuple(left["marks"]))
            self.assertEqual(row["zero_marks"], sorted(
                [m for m in left["marks"] if m > 2] + [m for m in right["marks"] if m <= 2]))
            if row["status"] == "supported_candidate":
                path = FIXTURE / "classes" / (row["id"] + ".json")
                self.assertEqual(json.loads(path.read_bytes())["request"], request)
        self.assertEqual(assignments, {tuple(i+1 for i in range(4) if mask & (1 << i)) for mask in range(16)})

    def test_exclusions_are_class_level(self):
        supported = next(r["request"] for r in self.held["loci"] if r["status"] == "supported_candidate")
        changed = copy.deepcopy(supported)
        changed["insertions"][0][1] = 1
        degree = inventory.classify(changed, [])
        self.assertEqual(degree["status"], "zero_vertex_degree")
        self.assertEqual(degree["rational_vertex_excess"][0]["dimension"], 0)
        changed["vertices"][1]["genus"] = 1
        unresolved = inventory.classify(changed, [])
        self.assertEqual(unresolved["status"], "uncovered")
        self.assertEqual(unresolved["unsupported_geometry"][0]["kind"], "positive_vertex_genus")
        changed["vertices"][1]["genus"] = 0
        changed["vertices"][1]["marks"] = [3]
        self.assertEqual(inventory.classify(changed, [])["status"], "uncovered")

    @unittest.skipUnless(os.environ.get("GKM_PRODUCER"), "Set GKM_PRODUCER under Sage Python")
    def test_pinned_enumerator(self):
        prefix = [sys.executable, "-B", inventory.__file__]
        producer = ["--producer", os.environ["GKM_PRODUCER"]]
        subprocess.run([*prefix, str(FIXTURE / "query.json"), *producer, "--output",
                        str(FIXTURE / "inventory.json"), "--classes", str(FIXTURE / "classes"),
                        "--check"], capture_output=True, check=True)
        with tempfile.TemporaryDirectory() as tmp:
            q, result = Path(tmp) / "query.json", Path(tmp) / "inventory.json"
            for mode, expected in [("positive genus", (32, 2, 0)), ("unstable tail", (8, 1, 0)),
                                   ("degree excess", (16, 0, 1))]:
                query = copy.deepcopy(self.query)
                if mode == "positive genus":
                    query["genus"] = 1
                elif mode == "unstable tail":
                    query["insertions"].pop(0)
                else:
                    query["insertions"][0][1] = 1
                q.write_text(json.dumps(query))
                subprocess.run([*prefix, str(q), *producer, "--output", str(result)],
                               capture_output=True, check=True)
                data = json.loads(result.read_bytes())
                counts = data["counts"]
                with self.subTest(mode=mode):
                    self.assertEqual((data["native_count"], counts["uncovered"], counts["zero_vertex_degree"]),
                                     expected)
                    self.assertEqual(data["complete_relative_to_native_enumeration"], expected[1] == 0)


if __name__ == "__main__":
    unittest.main()
