"""Replay ordered boundary claims with offline native plane calibration data."""
from fractions import Fraction
from math import factorial
from pathlib import Path
import json
import subprocess
import sys
import tempfile
import unittest

import gkm_novikov_action as nov
import gkm_packet_boundary as boundary
import gkm_plane_primitive_calibration as plane


ROOT = Path(__file__).resolve().parents[1]
CHECKER = ROOT / "scripts/gkm_packet_boundary.py"


def packet_files(directory, calibration):
    frame = calibration["request"]
    held = plane.serialized(calibration)
    data = nov.packet(frame["target"], frame["order"], frame["energy_bound"], held)
    calibration_path = directory / "calibration.json"
    packet_path = directory / "packet.json"
    calibration_path.write_bytes(held)
    packet_path.write_bytes(plane.serialized(data))
    return packet_path, calibration_path


def replay(directory, packet, calibration, request):
    query = directory / "boundary.json"
    certificate = directory / "Boundary.lean"
    query.write_text(json.dumps(request))
    run = subprocess.run(
        [sys.executable, "-B", str(CHECKER), str(query), "--packet", str(packet),
         "--calibration", str(calibration), "--certificate", str(certificate)],
        cwd=ROOT, capture_output=True, text=True,
    )
    return run, certificate


class PacketBoundaryTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plane = plane.calibration()

    def native_request(self):
        return {
            "target": "X0", "class": [1], "states": ["unit", "H", "pt", "unit", "H"],
            "genera": [0, 0], "sides": [0, 1, 0, 1, 0], "leg_psi": [0, 0, 0, 0, 0],
            "flag_psi": [0, 0], "kappa": [[], []], "output": "left", "coefficient": -1,
        }

    @classmethod
    def native_module(cls):
        # Each query has its own proof, while all of them use the identical
        # independently held native packet. Compile its algebraic laws once.
        if not hasattr(cls, "_verified_native"):
            temporary = tempfile.TemporaryDirectory()
            cls.addClassCleanup(temporary.cleanup)
            directory = Path(temporary.name)
            packet, calibration = packet_files(directory, cls.plane)
            frame = cls.plane["request"]
            raw = packet.read_bytes()
            held = calibration.read_bytes()
            checked = nov.check(raw, frame["target"], frame["order"], frame["energy_bound"], held)
            source, prefix = nov.lean_source(checked, held)
            module = "GWBoundaryPacket_" + nov.jet.sha(raw)[:16]
            boundary.verify_stage(directory, module, source,
                                  [(prefix, nov.audited_theorems(frame["order"]))], save_object=True)
            cls._verified_native = directory, module, prefix
        return cls._verified_native

    def verify_native_query(self, request):
        frame = self.plane["request"]
        selected = boundary.select(request, frame)
        directory, module, prefix = self.native_module()
        program, ns = boundary.query_source(prefix, request, frame, selected)
        boundary.verify_stage(directory, "Claim", boundary.QUERY_IMPORTS + f"import {module}\n" + program,
                              [(ns, boundary.AUDITED)])

    def test_native_line_and_classical_requests(self):
        line = self.native_request()
        classical = {**line, "class": [0], "states": ["pt", "unit", "H", "H", "unit"],
                     "output": "unchanged", "coefficient": 0}
        for request in (line, classical):
            with self.subTest(curve=request["class"], states=request["states"]):
                self.verify_native_query(request)

    def test_false_excess_coefficient(self):
        # -2 parses as an ordinary signed integer. The false equality must
        # fail in the query's Lean proof after its genuine packet succeeded.
        with self.assertRaisesRegex(ValueError, "Lean rejected Claim"):
            self.verify_native_query({**self.native_request(), "coefficient": -2})

    def test_decorated_vertex(self):
        # The external jet R(z) = exp(z) Id satisfies R(z) R(-z) = Id.
        # Use its unit-restoring translation and the native degree-zero frame.
        # Mbar_0,5 on each side retains psi_node² and kappa_1 * psi_old.
        frame = nov.request("X0", 4, 0)
        rank = range(frame["state_rank"])

        def scalar(value):
            return nov.jet.encode(nov.jet.RF.constant(value))

        coefficients = [Fraction(1, factorial(k)) for k in range(5)]
        matrices = [[[scalar(c if i == j else 0) for j in rank] for i in rank] for c in coefficients]
        translation = [[scalar(0) for _ in rank] for _ in range(2)]
        translation += [[scalar((-1)**(k + 1) * coefficients[k]) for _ in rank] for k in range(1, 5)]
        calibration = {"request": frame,
                       "rows": [{**self.plane["rows"][0], "r_matrix": matrices, "translation": translation}]}
        request = {
            "target": "X0", "class": [0], "states": ["H", "pt", "unit", "H",
                                                       "unit", "unit", "unit", "unit"],
            "genera": [0, 0], "sides": [0, 1, 0, 1, 0, 1, 0, 1],
            "leg_psi": [0, 0, 0, 1, 0, 0, 0, 0], "flag_psi": [1, 0],
            "kappa": [[], [[1, 1]]], "output": "left", "coefficient": -1,
        }
        with tempfile.TemporaryDirectory() as scratch:
            directory = Path(scratch)
            packet, held = packet_files(directory, calibration)
            run, certificate = replay(directory, packet, held, request)
            self.assertEqual(run.returncode, 0, run.stderr)
            result = json.loads(run.stdout)
            self.assertEqual(result["request"], request)
            self.assertEqual(result["calibration_sha256"], nov.jet.sha(held.read_bytes()))
            self.assertEqual(result["packet_sha256"], nov.jet.sha(packet.read_bytes()))
            for theorem in ("request_binding", "output_binding", "raw_coefficient", "weighted_contribution"):
                self.assertIn(f"#print axioms {result[theorem]}", certificate.read_text())
            self.assertEqual(result["input_codimension"], 4)
            self.assertEqual(result["factor_dimensions"], [2, 2])

            # Recheck selected slots on the literal graph written in the certificate.
            # Only its graph declarations are needed for this independent kernel check.
            certificate_text = certificate.read_text()
            namespace = result["request_binding"].rsplit(".", 1)[0]
            certificate_text = certificate_text.split(f"namespace {namespace}\n", 1)[1]
            declaration = certificate_text.index("def sides : Marks")
            graph = certificate_text[declaration:certificate_text.index("theorem request_binding", declaration)]
            flags = certificate_text[certificate_text.index("abbrev first : Flag input", declaration):
                                     certificate_text.index("theorem oneEdge", declaration)]
            target = next(line for line in certificate_text.splitlines() if line.startswith("def requested :"))
            probe = directory / "Slots.lean"
            probe.write_text(boundary.QUERY_IMPORTS + """
namespace BoundarySlots
noncomputable section
open AxiomaticGW AxiomaticGW.GKM GiventalRefinementTerms GiventalRefinementDecoration
open GiventalNodeOrbits Matrix
abbrev Marks := Fin 8
""" + graph + flags + target + """
example : requested = indices input + Finsupp.single (.flag ((0 : Fin 1), 0)) 1 := rfl

example : input.graph.legVertex 3 = (1 : Fin 2) ∧ input.legPsiPower 3 = 1 ∧ input.legPsiPower 1 = 0 ∧
    input.halfEdgePsiPower (0 : Fin 1) 0 = 1 ∧ input.halfEdgePsiPower (0 : Fin 1) 1 = 0 ∧
    input.kappaPower (1 : Fin 2) 1 = 1 ∧ input.kappaPower (0 : Fin 2) 1 = 0 := by
  simp [input, incidence, sides]
end
end BoundarySlots
""")
            audit = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(probe)],
                                   cwd=ROOT, capture_output=True, text=True)
            self.assertEqual(audit.returncode, 0, audit.stdout + audit.stderr)


if __name__ == "__main__":
    unittest.main()
