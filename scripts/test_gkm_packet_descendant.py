"""Ordered descendant queries bound to held native first-positive calibrations."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import gkm_blowup_primitive_queries as native
import gkm_novikov_action as nov
import gkm_packet_descendant as query_cli
import gkm_plane_primitive_calibration as plane


ROOT = Path(__file__).resolve().parents[1]
QUERY = {"target": "X0", "genus": 0, "class": [1],
         "insertions": [["H",1],["pt",0],["unit",0],["H",2]]}


class DescendantQuery(unittest.TestCase):
    def test_native_elliptic_archive_selection(self):
        query = {"target": "X2", "genus": 1, "class": [0, 0, 1], "insertions": [["H", 1]]}
        line = native.elliptic_row(query)
        self.assertEqual((line["direction"], line["ordinary"]), (2, [-1, 12]))
        exceptional = native.elliptic_row({**query, "class": [0, 1, 0], "insertions": [["E2", 1]]})
        self.assertEqual((exceptional["direction"], exceptional["ordinary"]), (1, [1, 12]))
        self.assertEqual(native.elliptic_row({**query, "class": [0, 1, 0]})["ordinary"], [0, 1])
        for change in ({"class": [0, 0, 0]}, {"genus": 2}, {"insertions": [["H", 0]]},
                       {"insertions": [["H", 1], ["unit", 0]]}, {"target": "X1", "class": [0, 1]}):
            with self.subTest(change=change):
                self.assertIsNone(native.elliptic_row({**query, **change}))

    def test_native_elliptic_packet(self):
        import gkm_blowup_primitive_calibration as blowup
        query = {"target": "X1", "genus": 1, "class": [1, 0], "insertions": [["E1", 1]]}
        calibration = plane.serialized(blowup.calibration("X1"))
        packet = plane.serialized(nov.packet("X1", 1, 1, calibration))
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            request, report, held, cert = [directory / name for name in
                                          ("request.json", "packet.json", "calibration.json", "Elliptic.lean")]
            request.write_text(json.dumps(query))
            report.write_bytes(packet)
            held.write_bytes(calibration)
            run = subprocess.run([sys.executable, "-B", str(ROOT / "scripts/gkm_packet_descendant.py"),
                                  str(request), "--packet", str(report), "--calibration", str(held),
                                  "--native", "--certificate", str(cert)], cwd=ROOT, capture_output=True, text=True)
            self.assertEqual(run.returncode, 0, run.stderr)
            result = json.loads(run.stdout)
            self.assertEqual(result["native_elliptic_ordinary_value"], [1, 12])
            owner = result["request_binding"].rsplit(".", 1)[0]
            for name in native.ELLIPTIC_AUDITED:
                self.assertEqual(result[name], owner + "." + name)
            self.assertIn("PrimitiveEllipticReplay.OneBlowup.Generator0.equivariant 1 2", cert.read_text())

    def test_substituted_exceptional_direction_in_native_query(self):
        import gkm_blowup_primitive_calibration as blowup
        claimed = blowup.calibration("X2")
        rows = {tuple(row["class"]): row for row in claimed["rows"]}
        first, second = rows[1, 0, 0], rows[0, 1, 0]
        for key in first.keys() - {"class"}:
            first[key], second[key] = second[key], first[key]
        held = plane.serialized(claimed)
        raw = plane.serialized(nov.packet("X2", 1, 1, held))
        nov.check(raw, "X2", 1, 1, held)
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            request, packet, calibration, proof = [directory / name for name in
                                                   ("q.json", "p.json", "c.json", "Result.lean")]
            request.write_text(json.dumps({"target": "X2", "genus": 1, "class": [1, 0, 0],
                                           "insertions": [["E1", 1]]}))
            packet.write_bytes(raw)
            calibration.write_bytes(held)
            result = subprocess.run([sys.executable, "-B", str(ROOT / "scripts/gkm_packet_descendant.py"),
                                     str(request), "--packet", str(packet), "--calibration", str(calibration),
                                     "--native", "--certificate", str(proof)], cwd=ROOT,
                                    capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("differs from native evidence", result.stderr)
            self.assertFalse(proof.exists())

    def test_stability_energy_order_and_labels(self):
        frame = nov.request("X0", 1, 3)
        selection = query_cli.select(QUERY, frame)
        self.assertEqual(selection, {"indices":[1,2,0,1],"powers":[1,0,0,2],"class_index":1,"dimension":1})
        for change, error in (({"insertions":[["H", 0]]}, "stable"),
                              ({"genus":2}, "loop order"), ({"class":[2]}, "energy bound"),
                              ({"target":"X1"}, "different targets"),
                              ({"class":[-1]}, "nonnegative"),
                              ({"insertions":[["H",0], ["H",True], ["pt",0]]}, "nonnegative"),
                              ({"insertions":[["E1",0]]*3}, "surface basis label")):
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                query_cli.select({**QUERY, **change}, frame)
        reordered = {**QUERY, "insertions": list(reversed(QUERY["insertions"]))}
        self.assertEqual(query_cli.select(reordered,frame)["powers"], [2,0,0,1])
        self.assertNotEqual(query_cli.select(reordered,frame), selection)
        # The packet format has no genus-specific dispatch table.
        higher = nov.request("X0", 6, 3)
        self.assertEqual(query_cli.select({**QUERY,"genus":3,"insertions":[]}, higher)["dimension"], 6)

    def test_native_query(self):
        source = plane.serialized(plane.calibration())
        packet = nov.packet("X0",1,3,source)
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory)
            request, report, held, cert = [out / x for x in ("query.json","packet.json","supplied.json","Desc.lean")]
            request.write_text(json.dumps(QUERY))
            report.write_bytes(plane.serialized(packet))
            held.write_bytes(source)
            run = subprocess.run([sys.executable, "-B", str(ROOT / "scripts/gkm_packet_descendant.py"), str(request),
                                  "--packet", str(report), "--calibration", str(held), "--certificate", str(cert),
                                  "--native-plane"],
                                 cwd=ROOT, capture_output=True, text=True)
            self.assertEqual(run.returncode, 0, run.stderr)
            result = json.loads(run.stdout)
            self.assertEqual(result["request"], QUERY)
            self.assertEqual(result["requested_power_bound"], 2)
            self.assertEqual(result["stable_dimension"], 1)
            self.assertTrue(result["descendant_expression"].endswith(".value"))
            self.assertTrue(result["ordinary_comparison"].endswith(".ordinary_comparison"))
            self.assertTrue(result["native_coefficients"].endswith(".exchanged_coefficients"))
            self.assertTrue(result["native_descendant"].endswith(".native_value"))
            self.assertNotIn("native_elliptic_value", result)
            self.assertIn("Specializes (value Z psi integration cal)", cert.read_text())

    def test_misordered_binding(self):
        with tempfile.TemporaryDirectory() as directory:
            # Change the packet indices, keeping its source rows, named request
            # and cotangent powers fixed. Challenge the exact kernel binding.
            frame = nov.request("X0", 1, 3)
            selected = query_cli.select(QUERY, frame)
            swapped = deepcopy(selected)
            swapped["indices"][:2] = reversed(swapped["indices"][:2])
            prefix = "AxiomaticGW.GKM.MisorderedPacketCheck"
            wrong, ns = query_cli.query_source(prefix, QUERY, frame, swapped)
            # The binding obligation is closed in the finite lists and does not
            # depend on recomputing class or matrix proofs.
            query_decls = wrong[:wrong.index("theorem stable :")]
            head = f"namespace {prefix}\nabbrev X := AxiomaticGW.SurfaceTarget.plane\ndef b1 : X.Curve := ![1]\nend {prefix}\n"
            bad = Path(directory) / "Misordered.lean"
            imports = "import AxiomaticGW.GKM.Fixtures.SmallQuantumGeneratorComparison\n"
            bad.write_text(imports + head + query_decls + f"#print axioms {ns}.request_binding\nend\nend {ns}\n")
            rejected = subprocess.run(["lake","env","lean","--threads=1",str(bad)], cwd=ROOT, capture_output=True, text=True)
            self.assertNotEqual(rejected.returncode, 0)
            self.assertRegex(rejected.stdout, rf"'{ns}\.request_binding' depends on axioms:\s*\[[^\]]*sorryAx")

    def test_changed_native_provenance(self):
        with tempfile.TemporaryDirectory() as directory:
            # A changed native evidence claim leaves the entire calibration
            # and all of its algebraic laws intact; challenge its separate source binding.
            out = Path(directory)
            request, report, held = [out / f for f in ("query.json", "packet.json", "claimed.json")]
            request.write_text(json.dumps(QUERY))
            claimed = plane.calibration()
            claimed["provenance"]["method"] = "unverified alternative"
            held.write_bytes(plane.serialized(claimed))
            report.write_bytes(plane.serialized(nov.packet("X0", 1, 3, held.read_bytes())))
            output = out / "WrongEvidence.lean"
            rejected = subprocess.run([sys.executable, "-B", str(ROOT / "scripts/gkm_packet_descendant.py"),
                                       str(request), "--packet", str(report), "--calibration", str(held),
                                       "--certificate", str(output), "--native-plane"],
                                      cwd=ROOT, capture_output=True, text=True)
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("differs from native evidence", rejected.stderr)
            self.assertFalse(output.exists())
