"""Offline binding of labelled F1 generator queries to the energy-two jet."""

from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

import gkm_hirzebruch_two as f1
import gkm_hirzebruch_two_binding as binding


CALIBRATION = f1.DIRECTORY / f1.FOLDER / "X1.json"
CALIBRATION_PIN = "ebd42cc91b3c0998f4bb7db661f1d38a09be8d00d57f74845ac4d17850b4526f"
PAIRS = f1.DIRECTORY / "gkm-elliptic-pairs"
COVERS = f1.DIRECTORY / "gkm-elliptic-covers"
# Query pins preserve marking order, even for equal ordinary results.
PAIRS_EXPECTED = {
    "ruling": ("235013ead1acf8f09fa7e5a7cd72254581a71656a2d13715d67fd39c1bbcb499", [-1, 12]),
    "exceptional": ("fef914feb8b4ebd15a1dd4713ef6a4c2388bbdcd3d6b6c9283a483c23d4c4fc2", [-1, 12]),
    "both": ("17890eb6fa0796d238d3382c3d102c55de39089042747e8bf94d09134894d8e6", [1, 12]),
    "power5": ("748c2be0a31661851ec2215e007379184d7656cea4a00e5a95bd911f40df193a", [0, 1]),
}
COVERS_EXPECTED = {
    "ruling": ("8a97a3ae453a0fff0ee1c43168ca4962bc5104fad6906f28ae0ae8d29a53d54c", [-1, 12]),
    "exceptional": ("9e8c47da8a8175e4d6023256f94f4c9d8544045a4bd9300db47e4e029a9e9759", [0, 1]),
    "exceptional-psi": ("3fa47386cd260eae56d275c12440d3891fc854e12f3a396c7a2735b578356b91", [1, 12]),
    "exceptional-square": ("bb9ac84cb9413b5c6094d83ae68993962117a40ed6272a0f23dff927db996c1d", [0, 1]),
}


def pins(directory):
    return dict(calibration_sha256=CALIBRATION_PIN, **{
        role + "_sha256": sha256((directory / (role + ".json")).read_bytes()).hexdigest()
        for role in ("query", "inventory", "classes")
    })


class HirzebruchQuery(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = CALIBRATION.read_bytes()
        cls.basis = json.loads(cls.raw)["request"]["surface_basis"]

    def check_archive(self, kind, directory, query_pin, value):
        expected = pins(directory)
        expected["query_sha256"] = query_pin
        folder = {"directory": directory} if kind == "pair" else {"cover": directory}
        source, audits, info = binding.prepare(self.raw, **folder, **expected)
        for key, digest in expected.items():
            self.assertEqual(info[key], digest)
        query = json.loads((directory / "query.json").read_bytes())
        self.assertEqual(info["query"], query)
        self.assertEqual(info["target"], "X1")
        self.assertEqual(info["classes"], [[0, 0], [1, 0], [0, 1], [2, 0]])
        self.assertEqual(info["imported_primary_classes"], [[0, 0], query["class"]])
        self.assertEqual(info["ordinary_value"], value)
        self.assertEqual(info["geometric_comparison"], "required")
        self.assertEqual(info["class_comparison_requires_top_detection"], kind == "pair")
        self.assertNotIn("kernel_checked", info)
        (ns, names), (owner, inventory) = audits
        self.assertEqual(info["surface_window"], ns + ".surfaceWindow")
        self.assertEqual(info["double_separating"], ns + ".double_separating")
        self.assertIn("HirzebruchTwoWindow.separating_double (surfaceWindow G H K) s t hd", source)
        for theorem in ("native_generator", "double_diagonal", "surfacePacketMetric", "surfacePacketUnit",
                        "surfaceWindow", "double_separating", f"submitted_{kind}_class",
                        f"submitted_{kind}", f"imported_{kind}"):
            self.assertIn(theorem, names)
            self.assertIn(f"#print axioms {ns}.{theorem}", source)
        for theorem in ("packet_binding", "hodge_inventory", "canonical_inventory", "ordinary_inventory"):
            self.assertIn(theorem, inventory)
            self.assertIn(f"#print axioms {owner}.{theorem}", source)

        d = query["class"].index(1)
        order = max(power for _, power in query["insertions"])
        self.assertEqual(info["imported_calibration_order"], order)
        full = source.split(f"theorem submitted_{kind}_class ", 1)[1].split(" :=\n", 1)[0]
        scalar = source.split(f"theorem submitted_{kind} ", 1)[1].split(" := by", 1)[0]
        imported = source.split(f"theorem imported_{kind} ", 1)[1].split(" := by", 1)[0]
        self.assertIn(f"{owner}.recordedClass", full)
        self.assertEqual("(detect :" in full, kind == "pair")
        self.assertNotIn("(detect :", scalar)
        self.assertIn(f"(generator X {d}) (generator_member {d})", scalar)
        self.assertIn(f"SurfaceGenusOne.queryValue? {owner}.request", scalar)
        self.assertIn(f"k ≤ {order}", imported)
        self.assertIn("CurveClassCohFT.reduce", imported)
        return query["insertions"], d, full, scalar, imported, info

    def test_pair_claims(self):
        for name, expected in PAIRS_EXPECTED.items():
            with self.subTest(name=name):
                marks, d, full, scalar, imported, info = self.check_archive("pair", PAIRS / name, *expected)
                (left, a), (right, b) = marks
                j, l = self.basis.index(left), self.basis.index(right)
                self.assertEqual(info["integral_requires_top_operations"], min(a, b) == 0)
                self.assertEqual("EllipticPairTopVolumes.Operations G" in scalar, min(a, b) == 0)
                self.assertIn(f"(generator X {d}) (generator_member {d})", full)
                self.assertIn(f"{a} {b} (Pi.single {j} 1) (Pi.single {l} 1) =", full)
                self.assertIn(f"![{a}, {b}] ![Pi.single {j} 1, Pi.single {l} 1]", scalar)
                self.assertIn(f"F.family.omega 1 _ stable (generator X {d})", imported)

    def test_cover_claims(self):
        for name, expected in COVERS_EXPECTED.items():
            with self.subTest(name=name):
                marks, d, full, scalar, imported, _ = self.check_archive("cover", COVERS / name, *expected)
                (state, power), = marks
                j = self.basis.index(state)
                self.assertIn(f"GeneratorProjection.ellipticClass X {d} (generator_member {d})", full)
                self.assertIn(f"(Pi.single {j} 1) {power} =", full)
                self.assertIn(f"(fun _ ↦ {power}) (fun _ ↦ Pi.single {j} 1)", scalar)
                self.assertIn(f"F.family.omega 1 _ GenusOnePsi.stableArity (generator X {d})", imported)

    @unittest.skipUnless(os.environ.get("GKM_QUADRATIC_LEAN") == "1", "Enable full Lean replays")
    def test_kernel_replay(self):
        for role, root, option in (("cover", COVERS, "cover"), ("pair", PAIRS, "directory")):
            directory = root / "ruling"
            with self.subTest(role=role), tempfile.TemporaryDirectory() as tmp:
                output = Path(tmp) / "Ruling.lean"
                result = binding.replay(self.raw, output, **{option: directory}, **pins(directory))
                self.assertEqual(result["ordinary_value"], [-1, 12])
                self.assertEqual(sha256(output.read_bytes()).hexdigest(), result["lean_sha256"])
                for name in ("submitted_" + role + "_class", "submitted_" + role, "imported_" + role):
                    self.assertTrue(any(t.endswith("." + name) for t in result["kernel_checked"]))

    def test_stale_pins(self):
        directory = PAIRS / "ruling"
        expected = pins(directory)
        for key in expected:
            with self.subTest(pin=key), self.assertRaisesRegex(ValueError, "digest"):
                binding.prepare(self.raw, directory=directory, **{**expected, key: "0"*64})
        with self.assertRaises(ValueError):
            binding.prepare(self.raw, query_sha256=expected["query_sha256"])

    def test_generator_identity(self):
        with self.assertRaisesRegex(ValueError, "different targets"):
            binding.prepare(self.raw, directory=PAIRS / "plane")
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp) / "ruling"
            shutil.copytree(PAIRS / "ruling", directory)
            path = directory / "query.json"
            query = json.loads(path.read_bytes())
            path.write_text("[]")
            with self.assertRaisesRegex(ValueError, "query object"):
                binding.prepare(self.raw, directory=directory)
            query["insertions"].reverse()
            path.write_text(json.dumps(query))
            with self.assertRaisesRegex(ValueError, "another query"):
                binding.prepare(self.raw, directory=directory)
            query["insertions"].reverse()
            # 2E has the same energy as the ruling and admits a positive splitting.
            query["class"] = [2, 0]
            path.write_text(json.dumps(query))
            with self.assertRaisesRegex(ValueError, "generator class"):
                binding.prepare(self.raw, directory=directory)

    def test_changed_coefficient_even_with_fresh_pins(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp) / "ruling"
            shutil.copytree(PAIRS / "ruling", directory)
            path = directory / "classes.json"
            packet = json.loads(path.read_bytes())
            # Change a lower-degree term invisible to the integrated scalar.
            row = next(r for r in packet["loci"] if r["native_integral"]["numerator"])
            term = next(t for t in row["terms"] if t["hodge"] == t["flag"] == 0)
            for _, coefficient in term["coefficient"]["numerator"]:
                coefficient[0] *= -1
            path.write_text(json.dumps(packet))
            with self.assertRaisesRegex(ValueError, "smoothing coefficient"):
                binding.prepare(self.raw, directory=directory, **pins(directory))

    def assert_cli_error(self, message, *args):
        result = subprocess.run([sys.executable, "-B", f1.__file__, *args],
                                capture_output=True, text=True, timeout=15)
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn(message, result.stderr)

    def test_one_query_only(self):
        with self.assertRaises(ValueError):
            binding.prepare(self.raw, directory=PAIRS / "ruling", cover=COVERS / "ruling")
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "query.lean"
            self.assert_cli_error("not allowed with argument", "replay", CALIBRATION, "--output", out,
                                  "--pair", PAIRS / "ruling", "--cover", COVERS / "ruling")
            for option, folder in (("--pair", PAIRS), ("--cover", COVERS)):
                self.assert_cli_error("Only replay", "check", CALIBRATION, option, folder / "ruling")
            # Both ruling archives specialize to -1/12. Their arities still distinguish the requests.
            for option, wrong in (("--pair", COVERS), ("--cover", PAIRS)):
                self.assert_cli_error("generator class", "replay", CALIBRATION, "--output", out,
                                      option, wrong / "ruling")
            self.assertFalse(out.exists())

    def test_cli_rejects_output_aliases(self):
        with tempfile.TemporaryDirectory() as tmp:
            calibration = Path(tmp) / "X1.json"
            calibration.write_bytes(self.raw)
            for kind, root in (("pair", PAIRS), ("cover", COVERS)):
                directory = shutil.copytree(root / "ruling", Path(tmp) / kind)
                for path in (calibration, directory / "query.json", directory / "inventory.json",
                             directory / "classes.json"):
                    original = path.read_bytes()
                    symlink = path.with_suffix(f".{kind}.symlink")
                    symlink.symlink_to(path)
                    hardlink = path.with_suffix(f".{kind}.hardlink")
                    os.link(path, hardlink)
                    for out in (path, symlink, hardlink):
                        with self.subTest(kind=kind, file=out.name):
                            role = "calibration" if path == calibration else kind
                            self.assert_cli_error(f"distinct {role} and Lean paths", "replay", calibration,
                                                  "--" + kind, directory, "--output", out)
                            self.assertTrue(out.samefile(path))
                            self.assertEqual(path.read_bytes(), original)


if __name__ == "__main__":
    unittest.main()
