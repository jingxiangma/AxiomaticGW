"""Coverage provenance, graph-bound exclusions, and assembly of a complete native query."""
import copy
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from gkm_locus_inventory_replay import inventory, replay, validate
from gkm_packet_descendant import verify_stage


CASE = inventory.FRAME.parent / "gkm-locus-inventory/strict-line"


class InventoryReplay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.query_raw = (CASE / "query.json").read_bytes()
        cls.inventory_raw = (CASE / "inventory.json").read_bytes()
        cls.query = json.loads(cls.query_raw)
        cls.data = json.loads(cls.inventory_raw)

    def test_missing_and_cross_query(self):
        with tempfile.TemporaryDirectory() as temp:
            with self.assertRaisesRegex(ValueError, "Missing class"):
                replay(self.query_raw, self.inventory_raw, Path(temp))
            changed = copy.deepcopy(self.query)
            changed["insertions"][0] = ["H", 0]
            with self.assertRaisesRegex(ValueError, "another query"):
                replay(json.dumps(changed).encode(), self.inventory_raw, Path(temp))
            with self.assertRaisesRegex(ValueError, "supplied digest"):
                replay(self.query_raw, self.inventory_raw, Path(temp), expected_sha256="0" * 64)

    def test_all_exclusions_recomputed(self):
        changed = copy.deepcopy(self.data)
        zero = next(r for r in changed["loci"] if r["status"] == "zero_insertion")
        zero["zero_marks"] = []
        with self.assertRaisesRegex(ValueError, "Unjustified"):
            validate(self.query, changed)
        changed = copy.deepcopy(self.data)
        changed["loci"].pop()
        with self.assertRaisesRegex(ValueError, "missing recorded"):
            validate(self.query, changed)

    def test_complete_class_and_misattributed_zero_cell(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "Complete.lean"
            receipt = replay(self.query_raw, self.inventory_raw, CASE / "classes",
                             require_complete=True, expected_sha256=hashlib.sha256(self.inventory_raw).hexdigest(),
                             output=path)
            self.assertEqual(receipt["class"], "recordedRawClass")
            ns = receipt["namespace"]
            # Find two same-state labels on different vertices. The altered state at
            # the recorded witness vertex is therefore still numerically zero.
            for index, row in enumerate(self.data["loci"]):
                if row["status"] != "zero_insertion":
                    continue
                m = row["zero_marks"][0]
                j, vertex = next((j, v) for j, v in enumerate(row["request"]["vertices"])
                                 if m in v["marks"])
                different = next((k for k, insertion in enumerate(self.query["insertions"], 1)
                                  if insertion == self.query["insertions"][m-1] and k not in vertex["marks"]), None)
                if different:
                    break
            else:
                self.fail("Expected an individually zero cell at an unrelated vertex")

            original = path.read_text()
            prelude = "\n".join(line for line in original.splitlines() if line.startswith("import "))
            block = ("namespace " + ns + original.split("namespace " + ns, 1)[1]).split(
                "/-- Each pair identifies the graph")[0]
            start = block.index("def zeroReferences :")
            end = block.index("theorem zero_reference_binding", start)
            before = block[start:end]
            forged = before.replace(f"({index},{j},{m})", f"({index},{j},{different})", 1)
            self.assertNotEqual(before, forged)
            block = block[:start] + forged + block[end:]
            body = prelude + "\nnoncomputable section\n" + block + "\nend " + ns + "\n"
            # Confirm the forged table still satisfies the numerical vanishing identity
            # on its own. The new binding check is what rejects the wrong marking.
            mark_start = body.index("theorem zero_reference_binding")
            mark_end = body.index("/-- A marked vertex", mark_start)
            numerical = body[:mark_start] + body[mark_end:] + "#print axioms " + ns + ".zero_insertions\n"
            verify_stage(Path(temp), "NumericalZero", numerical, [(ns, ["zero_insertions"])])
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                verify_stage(Path(temp), "WrongMark", body, [])


if __name__ == "__main__":
    unittest.main()
