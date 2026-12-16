"""Local packet review covers claims and diagnostics, never verification credit."""
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from check_blowup_packets import check_claim, printed_names, reports, review
from replay_blowup_phase2 import IDS, NS, sources


class Packets(unittest.TestCase):
    def test_first_blowup_order_and_value(self):
        text = sources("line")["assembly.Pair099"]
        query = {"target": "X1", "class": [1, 1], "genus": 2, "insertions": [["E1", 3], ["pt", 0]]}
        key = ("X1", (1, 1), (("E1", 3), ("pt", 0)))
        claim = dict(query=query, candidate=[1, 2880], theorem="claim99", numerical=True)
        check_claim(99, claim, key, text)
        for change in ({"candidate": [1, 1440]}, {"candidate": [True, 2880]},
                       {"query": dict(query, insertions=query["insertions"][::-1])}):
            with self.assertRaises(ValueError):
                check_claim(99, dict(claim, **change), key, text)

    def test_auxiliary_reports(self):
        src = "namespace Test\n#print axioms auxiliary\n#print axioms Test.result\nend Test\n"
        aux = "'Test.auxiliary' depends on axioms: [propext]\n"
        row = "'Test.result' depends on axioms: [Quot.sound]\n"
        self.assertEqual(reports(src, aux + row)["Test.result"], ["Quot.sound"])
        for bad in (row, aux + row * 2, row + aux, aux.replace("propext", "extraInput") + row,
                    aux + row + "warning: unused variable\n"):
            with self.assertRaises(ValueError):
                reports(src, bad)

    def test_imports_and_stale_sources(self):
        files = sources("triple-line")
        # Supply the historical index as a local fixture. It is closed in today's ledger.
        pending = {"X2": {4: ("X2", (0, 0, 3), (("pt", 3),))}}
        steps = []
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for module, text in files.items():
                src = root / (module.replace(".", "/") + ".lean")
                src.parent.mkdir(exist_ok=True)
                src.write_text(text)
                deps = [line.split()[1] for line in text.splitlines() if line.startswith("import ")]
                steps.append(dict(module=module, imports=deps, rows=[], audits=printed_names(text),
                                  sha256=sha256(src.read_bytes()).hexdigest()))
            steps[-1]["rows"] = [4]
            steps[-1]["audits"].remove(NS + "row4")
            query = {"target": "X2", "genus": 2, "class": [0, 0, 3], "insertions": [["pt", 3]]}
            statement = "CheckedDescendant 0 (⟨2, ![0, 0, 3], [⟨.point, 3⟩]⟩ : SurfaceQuery .blowupTwo) (0)"
            row = dict(module=steps[-1]["module"], theorem=NS + "row4",
                       query=query, statement=statement, numerical=True)
            libs = sorted({m for s in steps for m in s["imports"] if m.startswith("AxiomaticGW.")})
            data = dict(target="X2", steps=steps, prerequisites=libs, rows={"4": row})
            manifest = root / "plan.json"
            manifest.write_text(json.dumps(data))
            result = review(root, pending)
            self.assertEqual(result.dependencies([4]), list(files))
            self.assertFalse(result.finished)
            with self.assertRaises(ValueError):
                review(root, {"X2": {}})
            with self.assertRaises(ValueError):
                result.dependencies([IDS[1]])
            steps[-1]["rows"].append(4)
            manifest.write_text(json.dumps(data))
            with self.assertRaises(ValueError):
                review(root, pending)
            steps[-1]["rows"].pop()
            manifest.write_text(json.dumps(data))
            src.write_text(text.replace("⟨.point, 3⟩", "⟨.unit, 3⟩"))
            with self.assertRaisesRegex(ValueError, "Changed source"):
                review(root, pending)


if __name__ == "__main__":
    unittest.main()
