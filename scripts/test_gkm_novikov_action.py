"""Exact full-class finite Novikov calibration gates, independent of numerical GW benchmarks."""
from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import gkm_novikov_action as nov
import gkm_semisimple_action as jet

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/gkm_novikov_action.py"


def raw(x):
    return json.dumps(x, sort_keys=True).encode()


def source(target, order, energy):
    # A supplied formal calibration with R=exp(zA), using the audited projector frame.
    req = nov.request(target, order, energy)
    size = req["state_rank"]
    frame, _ = jet.frame_request(target)
    e = list(map(jet.RF.from_json, req["euler"]))
    one, zero = jet.RF.constant(1), jet.RF.constant(0)
    classes = list(map(tuple, req["classes"]))
    origin = classes[0]
    a = {b: (1 if b == origin else 1 + sum((i+2)*c for i,c in enumerate(b))) for b in classes}
    def diagonal(coeffs):
        return [[jet.encode(v if i == j else zero) for j in range(size)] for i,v in enumerate(coeffs)]
    rows = []
    for b in classes:
        g = [one / p if b == origin else zero for p in e]
        h = [p if b == origin else zero for p in e]
        r = [diagonal([one if b == origin else zero]*size)]
        t = [[jet.encode(zero)]*size for _ in range(2)]
        if order > 0:
            r.append(diagonal([jet.RF.constant(a[b])]*size))
            t.append([jet.encode(jet.RF.constant(a[b]))]*size)
        if order > 1:
            quadratic = Fraction(sum(a[x]*a[y] for x,y in nov.splits(b)),2)
            r.append(diagonal([jet.RF.constant(quadratic)]*size))
            t.append([jet.encode(jet.RF.constant(-quadratic))]*size)
        if order > 2:
            cubic = Fraction(sum(a[x]*a[y]*a[z] for xy,z in nov.splits(b)
                                 for x,y in nov.splits(xy)), 6)
            r.append(diagonal([jet.RF.constant(cubic)]*size))
            t.append([jet.encode(jet.RF.constant(cubic))]*size)
        rows.append({"class": list(b), "metric": list(map(jet.encode,g)), "inverse_metric": list(map(jet.encode,h)),
                     "r_matrix": r, "translation": t,
                     "surface_to_projector": frame["basis_to_fixedpoint"] if b == origin else diagonal([zero]*size),
                     "projector_to_surface": frame["fixedpoint_to_basis"] if b == origin else diagonal([zero]*size)})
    return {"request": req, "rows": rows}


def moving_plane():
    src = source("X0", 1, 3)
    base, line = src["rows"]
    e, f, _ = map(jet.RF.from_json, src["request"]["euler"])
    zero = jet.encode(jet.RF.constant(0))
    # M*1=0, and the first-order variation of P is M*P₀. The two changed
    # diagonal norms cancel the diagonal part of MᵀG₀+G₀M.
    u = jet.RF.constant(1)
    m = [[u,-1*u,0],[f/e,-1*f/e,0],[0,0,0]]
    p0, q0 = [nov.codec.matrix(base[k], 3) for k in ("surface_to_projector", "projector_to_surface")]
    line["surface_to_projector"] = [[jet.encode(sum(m[i][k]*p0[k][j] for k in range(3)))
                                       for j in range(3)] for i in range(3)]
    line["projector_to_surface"] = [[jet.encode(-1*sum(q0[i][k]*m[k][j] for k in range(3)))
                                       for j in range(3)] for i in range(3)]
    line["metric"] = [jet.encode(-2*u/e), jet.encode(2*u/e), zero]
    line["inverse_metric"] = [jet.encode(2*e), jet.encode(-2*f*f/e), zero]
    def put(row, i, j, value):
        row["r_matrix"][1][i][j] = jet.encode(value)
        old = jet.RF.from_json(row["translation"][2][i])
        row["translation"][2][i] = jet.encode(old + value)
    put(base, 0, 1, e)
    put(base, 1, 0, f)
    put(line, 0, 1, 2*e + 2*f)
    return src


class NovikovAction(unittest.TestCase):
    def test_ordered_convolution_and_distinct_classes(self):
        src = source("X1", 2, 2)
        data = raw(src)
        report = nov.packet("X1", 2, 2, data)
        self.assertEqual(report["request"]["classes"], [[0,0],[1,0],[0,1],[2,0]])
        self.assertEqual(list(nov.splits((2,0))), [((0,0),(2,0)),((1,0),(1,0)),((2,0),(0,0))])
        nov.check(raw(report), "X1", 2, 2, data)
        # At equal energy both are complete, nonzero and independently identifiable.
        wrong = deepcopy(report)
        rows = wrong["rows"]
        rows[2], rows[3] = rows[3], rows[2]
        with self.assertRaisesRegex(ValueError,"complete ordered"):
            nov.check(raw(wrong), "X1", 2, 2, data)
        wrong = deepcopy(src)
        wrong["rows"][-1]["metric"] = [jet.encode(jet.RF.constant(1))]*4
        with self.assertRaisesRegex(ValueError, "Inverse metric"):
            nov.check(raw(nov.packet("X1", 2, 2, raw(wrong))), "X1", 2, 2, raw(wrong))
        wrong = deepcopy(src)
        wrong["rows"][-1]["translation"][3][0] = jet.encode(jet.RF.constant(0))
        with self.assertRaisesRegex(ValueError, "Flat-unit"):
            nov.check(raw(nov.packet("X1", 2, 2, raw(wrong))), "X1", 2, 2, raw(wrong))

    def test_window_uses_submitted_jet_and_full_energy(self):
        for target, energy in (("X0", 3), ("X1", 2), ("X2", 1)):
            with self.subTest(target=target):
                data = raw(source(target, 2, energy))
                code, ns = nov.lean_source(nov.packet(target, 2, energy, data), data)
                for theorem in ("surfacePacketMetric", "surfacePacketUnit", "surfaceWindow"):
                    self.assertIn(theorem, nov.audited_theorems(2))
                    self.assertEqual(code.count(f"#print axioms {ns}.{theorem}\n"), 1)
                window = code.split("theorem surfaceWindow ", 1)[1].split(" :=\n", 1)[0]
                self.assertIn(f"CurveClassWindow.Laws (D := D) (E := {energy}) (C := C) 2", window)
                self.assertIn("frameCertified.flatTensor certified β hb l (Z l S)", window)
                self.assertNotIn("surfaceGenusTwo", code)
                self.assertNotIn("cubicInputs", code)

    def test_cubic_inputs_bind_every_curve(self):
        for target, energy in (("X0", 3), ("X1", 2), ("X2", 1)):
            with self.subTest(target=target):
                data = raw(source(target, 3, energy))
                report = nov.packet(target, 3, energy, data)
                nov.check(raw(report), target, 3, energy, data)
                code, ns = nov.lean_source(report, data)
                for theorem in ("cubicInputs", "surfaceGenusTwo", "surfaceGenusTwoSewing"):
                    self.assertIn(theorem, nov.audited_theorems(3))
                    self.assertEqual(code.count(f"#print axioms {ns}.{theorem}\n"), 1)
                self.assertIn(f"theorem cubicInputs (r : Fin {len(report['rows'])})", code)
                self.assertIn("frameCertified.flatTensor certified β hb 2 Z", code)
                self.assertIn(f"CurveClassWindow.GenusTwoSewing (D := D) (E := {energy})", code)
                self.assertIn("frameCertified.flatTensor_genusTwoSewing certified", code)
                # A paired diagonal change satisfies the jet laws through degree three.
                # It must still fail against the separate source at this positive class.
                row = report["rows"][-1]
                for table in (row["r_matrix"][3][0], row["translation"][4]):
                    table[0] = jet.encode(jet.RF.from_json(table[0]) + 1)
                with self.assertRaisesRegex(ValueError, "independently held calibration"):
                    nov.check(raw(report), target, 3, energy, data)

    def test_order_three_window(self):
        # Check both curve rows of a formal exponential, including its first positive coefficient.
        src = source("X0", 3, 3)
        self.assertEqual([row["class"] for row in src["rows"]], [[0], [1]])
        with tempfile.TemporaryDirectory() as directory:
            folder = Path(directory)
            external, packet, certificate = [folder / f for f in ("supplied.json", "jet.json", "Jet.lean")]
            external.write_bytes(raw(src))
            base = [sys.executable, "-B", str(SCRIPT)]
            opts = ["--target", "X0", "--order", "3", "--energy", "3", "--calibration", str(external)]
            subprocess.run(base + ["export", *opts, "--output", str(packet)], check=True, capture_output=True)
            result = subprocess.run(base + ["replay", str(packet), *opts, "--output", str(certificate)],
                                    capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            receipt = json.loads(result.stdout)
            prefix = receipt["theorem"].removesuffix("certified")
            self.assertEqual(receipt["surface_window"], prefix + "surfaceWindow")
            self.assertEqual(receipt["cubic_inputs"], prefix + "cubicInputs")
            self.assertEqual(receipt["surface_genus_two"], prefix + "surfaceGenusTwo")
            self.assertEqual(receipt["genus_two_sewing"], prefix + "surfaceGenusTwoSewing")
            self.assertIn("GiventalNovikovJet.Certified D 3 3", certificate.read_text())
            self.assertIn("theorem cubicInputs (r : Fin 2)", certificate.read_text())

    def test_moving_metric_compensates_off_diagonal_loop(self):
        src = moving_plane()
        line = src["rows"][1]
        zero = jet.encode(jet.RF.constant(0))
        data = raw(src)
        nov.check(raw(nov.packet("X0", 1, 3, data)), "X0", 1, 3, data)
        broken = deepcopy(src)
        broken["rows"][1]["projector_to_surface"] = [[zero]*3 for _ in range(3)]
        with self.assertRaisesRegex(ValueError, "Moving basis inverse"):
            nov.check(raw(nov.packet("X0", 1, 3, raw(broken))), "X0", 1, 3, raw(broken))
        line["r_matrix"][1][0][1] = zero
        line["translation"][2][0] = jet.encode(jet.RF.constant(3))
        data = raw(src)
        with self.assertRaisesRegex(ValueError, "Symplectic coefficient"):
            nov.check(raw(nov.packet("X0", 1, 3, data)), "X0", 1, 3, data)

    def test_independent_source_binding(self):
        src = source("X2", 1, 1)
        data = raw(src)
        report = nov.packet("X2", 1, 1, data)
        s, t = report["rows"][1:3]
        # Exchanging complete first-order calibration columns preserves the jet laws,
        # while the separate source distinguishes the two equal-energy curve classes.
        for field in ("r_matrix", "translation"):
            s[field], t[field] = t[field], s[field]
        with self.assertRaisesRegex(ValueError, "independently held calibration"):
            nov.check(raw(report), "X2", 1, 1, data)
        wrong = deepcopy(src)
        wrong["request"]["curve_generators"].reverse()
        with self.assertRaisesRegex(ValueError, "different curve or projector frame"):
            nov.packet("X2", 1, 1, raw(wrong))

    def test_order_zero_certifies_only_the_available_unit_data(self):
        data = raw(source("X0", 0, 0))
        packet = nov.packet("X0", 0, 0, data)
        proof, prefix = nov.lean_source(packet, data)
        self.assertIn(f"#print axioms {prefix}.unitTranslation", proof)
        self.assertIn(f"#print axioms {prefix}.surfaceFormalBoundaryCoefficient", proof)
        for name in ("surfaceSmoothBoundaryCoefficient", "surfaceHandleDiscrepancy",
                     "surfaceSeparatingDiscrepancy", "surfaceSmoothHandle", "surfaceSmoothSeparating"):
            self.assertIn(f"#print axioms {prefix}.{name}", proof)
        self.assertIn(f"#print axioms {prefix}.surfaceHandleRealization", proof)
        self.assertIn(f"#print axioms {prefix}.surfaceSeparatingRealization", proof)
        self.assertNotIn("surfaceWindow", proof)
        self.assertNotIn("surfaceFourPointUnit", proof)
        self.assertNotIn("surfaceTwoPointEllipticSewing", proof)
        self.assertNotIn("surfaceRationalTailSelf", proof)
        self.assertNotIn("surfaceRationalTailHandle", proof)
        self.assertNotIn("surfaceBoundaryMarkedSelf", proof)
        self.assertNotIn("surfaceBoundaryUncrossed", proof)
        self.assertNotIn("surfaceSeparatingEraseCrossed", proof)
        self.assertNotIn("surfaceSeparatingResidual", proof)
        self.assertNotIn("surfaceSeparatingOfRationalCover", proof)
        with tempfile.TemporaryDirectory() as directory:
            certificate = Path(directory) / "OrderZero.lean"
            certificate.write_text(proof)
            result = subprocess.run(["lake", "env", "lean", "--threads=1", "-DwarningAsError=true",
                                     str(certificate)], cwd=ROOT, capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_public_replay(self):
        with tempfile.TemporaryDirectory() as directory:
            folder = Path(directory)
            external, packet, certificate = [folder / f for f in ("supplied.json", "jet.json", "Jet.lean")]
            external.write_bytes(raw(moving_plane()))
            base = [sys.executable, "-B", str(SCRIPT)]
            opts = ["--target","X0","--order","1","--energy","3","--calibration",str(external)]
            subprocess.run(base + ["export", *opts, "--output", str(packet)], check=True, capture_output=True)
            p = subprocess.run(base + ["replay", str(packet), *opts, "--output", str(certificate)],
                               capture_output=True, text=True)
            self.assertEqual(p.returncode, 0, p.stderr)
            answer = json.loads(p.stdout)
            self.assertNotIn("surface_window", answer)
            self.assertNotIn("surfaceWindow", certificate.read_text())
            self.assertTrue(answer["theorem"].endswith(".certified"))
            self.assertTrue(answer["moving_frame"].endswith(".frameCertified"))
            self.assertTrue(answer["surface_class_expression"].endswith(".surfaceClassExpression"))
            self.assertTrue(answer["stable_descendant"].endswith(".stableDescendant"))
            self.assertTrue(answer["unit_translation"].endswith(".unitTranslation"))
            self.assertTrue(answer["surface_four_point_unit"].endswith(".surfaceFourPointUnit"))
            self.assertTrue(answer["surface_two_point_elliptic_sewing"].endswith(".surfaceTwoPointEllipticSewing"))
            for key, name in (("surface_boundary_marked_self", "surfaceBoundaryMarkedSelf"),
                              ("surface_separating_residual", "surfaceSeparatingResidual"),
                              ("surface_separating_of_rational_cover", "surfaceSeparatingOfRationalCover"),
                              ("surface_separating_erase_crossed", "surfaceSeparatingEraseCrossed"),
                              ("surface_boundary_uncrossed", "surfaceBoundaryUncrossed"),
                              ("surface_smooth_handle", "surfaceSmoothHandle"),
                              ("surface_smooth_separating", "surfaceSmoothSeparating"),
                              ("surface_smooth_boundary_coefficient", "surfaceSmoothBoundaryCoefficient"),
                              ("surface_handle_discrepancy", "surfaceHandleDiscrepancy"),
                              ("surface_separating_discrepancy", "surfaceSeparatingDiscrepancy")):
                self.assertEqual(answer[key], answer["theorem"].removesuffix("certified") + name)
            self.assertEqual(answer["surface_handle_realization"],
                             answer["theorem"].removesuffix("certified") + "surfaceHandleRealization")
            self.assertEqual(answer["surface_separating_realization"],
                             answer["theorem"].removesuffix("certified") + "surfaceSeparatingRealization")
            self.assertEqual(answer["surface_formal_boundary_coefficient"],
                             answer["theorem"].removesuffix("certified") + "surfaceFormalBoundaryCoefficient")
            self.assertEqual(answer["surface_rational_tail_self"],
                             answer["theorem"].removesuffix("certified") + "surfaceRationalTailSelf")
            self.assertEqual(answer["surface_rational_tail_handle"],
                             answer["theorem"].removesuffix("certified") + "surfaceRationalTailHandle")
            self.assertIn("GiventalNovikovJet.Certified D 3 1", certificate.read_text())
            altered = json.loads(packet.read_bytes())
            altered["rows"][1]["translation"][2][0] = jet.encode(jet.RF.constant(0))
            forged = folder / "FalseTranslation.lean"
            code, namespace = nov.lean_source(altered, external.read_bytes())
            forged.write_text(code)
            bad = subprocess.run(["lake", "env", "lean", "--threads=1", str(forged)],
                                 cwd=ROOT, capture_output=True, text=True)
            self.assertNotEqual(bad.returncode, 0)
            self.assertRegex(bad.stdout, rf"'{namespace}\.certified' depends on axioms:\s*\[[^\]]*sorryAx")
            self.assertRegex(bad.stdout, rf"'{namespace}\.source_binding' depends on axioms:\s*\[[^\]]*sorryAx")

            # A different positive scalar diagonal plus its matching translation
            # remains a genuine symplectic jet. Only the independent source binding
            # should reject the substitution.
            coherent = json.loads(packet.read_bytes())
            row = coherent["rows"][1]
            for table, index in ((row["r_matrix"][1][0], 0), (row["translation"][2], 0)):
                table[index] = jet.encode(jet.RF.from_json(table[index]) + 1)
            changed = folder / "DifferentValidJet.lean"
            code, namespace = nov.lean_source(coherent, external.read_bytes())
            changed.write_text(code)
            alternate = subprocess.run(["lake", "env", "lean", "--threads=1", str(changed)],
                                       cwd=ROOT, capture_output=True, text=True)
            self.assertNotEqual(alternate.returncode, 0)
            from gw_query import checked_axioms
            checked_axioms(alternate.stdout, namespace + ".certified")
            self.assertRegex(alternate.stdout, rf"'{namespace}\.source_binding' depends on axioms:\s*\[[^\]]*sorryAx")
