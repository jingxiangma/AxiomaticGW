"""Fast source and rejection tests. Numerical acceptance requires the offline Lean runs."""
import re
import unittest
from unittest.mock import patch

import replay_bl2_ruling_squares as ruling
import replay_blowup_phase2 as pairs


class OrderedPackets(unittest.TestCase):
    def test_dependency_order_and_claims(self):
        for track, (generate, _, count, prefix, indices) in pairs.TRACKS.items():
            with self.subTest(track=track):
                packets = pairs.sources(track)
                self.assertEqual(len(packets), len(list(generate())))
                names = set()
                seen = set()
                for module, source in packets.items():
                    for imported in re.findall(r"^import (\S+)", source, re.M):
                        if not imported.startswith("AxiomaticGW."):
                            self.assertIn(imported, seen)
                    seen.add(module)
                    # Duplicate local names in distinct namespaces are allowed.
                    for name in re.findall(r"^#print axioms (\w+)$", source, re.M):
                        names.add((module, name))
                self.assertEqual(len(names), count)
                body = list(packets.values())[-1]
                for i in indices:
                    name = prefix.split(".")[-1] + str(i)
                    self.assertEqual(body.count(f"theorem {name} :"), 1)
                    self.assertEqual(body.count(f"#print axioms {name}\n"), 1)

    def test_unit_ancestor_binding(self):
        files = pairs.sources("triple-unit-ancestor")
        self.assertEqual(len(files), 12)
        self.assertIn("oneMarkingKey (X := X) ![0, 0, 3] (.unit) 5", files["higher.Base"])
        for j in range(10):
            self.assertIn(f"graph ![0, 0, 3] (.unit) 3 {j} = (0) := by",
                          files[f"marked.Square50G{j}"])
        square = files["higher.Square050"]
        self.assertIn("ancestorValueWith terminals (key 50) = 0", square)
        self.assertIn("(leading ![0, 0, 3] (.unit) 3)", square)
        self.assertNotIn("CheckedDescendant", square)

    def test_literal_hyperplanes(self):
        body = pairs.sources("hyperplane")["hyper.Exact"]
        for curve, first in ((3, 188), (4, 219)):
            for x in range(1, curve + 1):
                y = curve + 1 - x
                self.assertIn(
                    f"theorem exact{first+x-1} : CheckedDescendant 0\n"
                    f"    (⟨2, ![{curve}, 0], [⟨.hyperplane, {x}⟩, ⟨.hyperplane, {y}⟩]⟩"
                    " : SurfaceQuery .hirzebruchOne) 0 := by", body)

    def test_altered_claim_rejected(self):
        generate, *settings = pairs.TRACKS["line"]
        edited = [(name, text.replace("1/2880", "1/1440")) for name, text in generate()]
        with patch.dict(pairs.TRACKS, {"line": (lambda: iter(edited), *settings)}):
            with self.assertRaises(ValueError):
                pairs.sources("line")

    def test_bad_reports_rejected(self):
        text = pairs.sources("hyperplane")["hyper.Exact"]
        for invalid in ("", "'exact188' depends on axioms: [propext]"):
            with self.assertRaises(ValueError):
                pairs.audit(text, invalid)
        for invalid in ("", "warning: incomplete\n", "'checked_j8i0' depends on axioms: [propext]"):
            with self.assertRaises(ValueError):
                ruling.audit(invalid)

    def test_ordered_rulings(self):
        text = ruling.source()
        for i in range(2):
            self.assertIn(f"theorem checked_j8i{i} (f : Bool)", text)
            self.assertIn(f"let n := native 8 {i} f", text)
            self.assertIn(f"pointFreePart {i} (profile 8) g", text)


if __name__ == "__main__":
    unittest.main()
