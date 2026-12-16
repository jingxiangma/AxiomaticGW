"""Check archived blowup tensors, including identities over QQ(x,y) under Sage Python."""
import copy
from fractions import Fraction
from pathlib import Path
import tempfile
import unittest

import gkm_blowup_primitive_calibration as native
import gkm_novikov_action as exchange
import gkm_semisimple_action as jet


TWO = "gkm-first-calibration-comparison.json"
THREE = "gkm-small-quantum-generators.json"
ONE = "gkm-elliptic-primitive.json"
CLASSES = {"X1": {(1, 0)}, "X2": {(1, 0, 0), (0, 1, 0), (0, 0, 1)}}


def evaluate(table, x, y):
    if isinstance(table, list):
        return [evaluate(entry, x, y) for entry in table]

    def polynomial(terms):
        return sum((x**i * y**j * a/b for (i, j), (a, b) in terms), 0*x)

    return polynomial(table["numerator"]) / polynomial(table["denominator"])


def multiply(left, right):
    return [[sum(a*b for a, b in zip(row, col)) for col in zip(*right)] for row in left]


class BlowupPrimitiveCalibrationTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sources = {target: native.calibration(target) for target in CLASSES}
        cls.archives = {key: jet.decode((native.DIRECTORY / key).read_bytes())["cases"]
                        for key in (TWO, THREE, ONE)}

    def test_native_correlators(self):
        self.check_all_classes(((Fraction(11), Fraction(3)), (Fraction(-3), Fraction(7))))

    def test_native_correlators_over_function_field(self):
        try:
            from sage.all import PolynomialRing, QQ
        except ImportError:
            self.skipTest("Run under Sage Python for the symbolic QQ(x,y) comparison")
        field = PolynomialRing(QQ, names=("x", "y")).fraction_field()
        self.check_all_classes((field.gens(),))

    def check_all_classes(self, points):
        for target, classes in CLASSES.items():
            frame, _ = jet.frame_request(target)
            rows = {tuple(row["class"]): row for row in self.sources[target]["rows"]}
            self.assertEqual(set(rows), classes | {(0,)*len(frame["energy_weights"])})
            for curve in sorted(classes):
                for x, y in points:
                    with self.subTest(target=target, curve=curve, x=x, y=y):
                        self.check_correlators(target, curve, frame, rows[curve], x, y)

    def check_correlators(self, target, curve, frame, packet_row, x, y):
        def value(table):
            return evaluate(table, x, y)

        def cases(name):
            return [r for r in self.archives[name] if r["target"] == target and tuple(r["class"]) == curve]

        basis = frame["basis"]
        n = range(len(basis))
        B, Q, surface_metric, e, c1 = (value(frame[key]) for key in
                                        ("basis_to_fixedpoint", "fixedpoint_to_basis", "metric",
                                         "euler", "c1_coordinates"))
        dB, dQ, dG, dH = (value(packet_row[key]) for key in
                           ("surface_to_projector", "projector_to_surface", "metric", "inverse_metric"))
        R = value(packet_row["r_matrix"][1])
        chi = [sum(a*x + b*y for a, b in tangent) for tangent in frame["tangent_characters"]]
        two, = (r for r in cases(TWO) if r["inverse_loop_power"] == 1 and r["tail_psi_power"] == 0)
        self.assertEqual(two["energy"], sum(a*b for a, b in zip(curve, frame["energy_weights"])))
        raised = multiply(B, multiply(value(two["operator_equivariant"]), Q))
        paired = value(two["paired_equivariant"])
        # The source independently recorded the already raised two-point operator.
        for i in n:
            for j in n:
                if i != j:
                    gap = (chi[i]-chi[j]) / two["energy"]
                    self.assertEqual(R[i][j], -raised[i][j] / gap**2)
                self.assertEqual(sum(dB[i][k]*Q[k][j] + B[i][k]*dQ[k][j] for k in n), 0)
                d_gram = sum(surface_metric[k][l] * (Q[k][i]*dQ[l][j] + dQ[k][i]*Q[l][j])
                             for k in n for l in n)
                self.assertEqual(d_gram, dG[i] if i == j else 0)
            self.assertEqual(dH[i], -e[i]**2*dG[i])
        self.assertEqual(value(packet_row["translation"][2]), [sum(row) for row in R])

        # Reconstruct all raw three-point correlations from the diagonal product and metric.
        cubics = cases(THREE)
        self.assertEqual(len(cubics), len(n)*(len(n)+1)*(len(n)+2)//6)
        for r in cubics:
            a, b, c = [basis.index(label) for label in r["labels"]]
            actual = sum(dG[i]*B[i][a]*B[i][b]*B[i][c]
                         + (dB[i][a]*B[i][b]*B[i][c] + B[i][a]*dB[i][b]*B[i][c]
                            + B[i][a]*B[i][b]*dB[i][c])/e[i] for i in n)
            self.assertEqual(actual, value(r["equivariant"]))

        elliptic = cases(ONE)
        by_mark = {(r["powers"][0], basis.index(r["labels"][0])): value(r["equivariant"])
                   for r in elliptic}
        self.assertTrue(any(by_mark[1, k] for k in n))
        for k in n:
            # Integrate the translation and inverse leg with 1/24 and the self-loop with 1/2.
            leg = sum(R[i][j]*(B[i][k]-B[j][k]) for i in n for j in n)
            loop = sum(-dB[i][k]*chi[i]/(12*e[i]) + B[i][k]*R[i][i] for i in n)
            self.assertEqual(leg/24 + loop/2, by_mark[0, k])
            # The psi descendant also carries its contracted two-point tail.
            self.assertEqual((sum(dB[i][k] for i in n) - sum(c1[i]*paired[i][k] for i in n))/24,
                             by_mark[1, k])

    def test_substituted_class_payload(self):
        expected = self.sources["X2"]
        submitted = copy.deepcopy(expected)
        rows = {tuple(r["class"]): r for r in submitted["rows"]}
        first, second = rows[1, 0, 0], rows[0, 1, 0]
        for key in first.keys() - {"class"}:
            first[key], second[key] = second[key], first[key]
        raw = native.serialized(submitted)
        packet = native.serialized(exchange.packet("X2", 1, 1, raw))
        # Swapping two complete square-zero directions preserves the bare window identities.
        exchange.check(packet, "X2", 1, 1, raw)
        with self.assertRaisesRegex(ValueError, "differs from native evidence"):
            native.check_native("X2", raw, expected)

    def test_substituted_underlying_archive(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in (TWO, THREE, ONE):
                (root / name).write_bytes((native.DIRECTORY / name).read_bytes())
            elliptic = jet.decode((root / ONE).read_bytes())
            # Relabel the two exceptional classes underneath an otherwise unchanged producer pin.
            for row in elliptic["cases"]:
                if row["target"] == "X2":
                    a, b, c = row["class"]
                    row["class"] = [b, a, c]
            (root / ONE).write_bytes(native.serialized(elliptic))
            with self.assertRaisesRegex(ValueError, "elliptic archive digest"):
                native.calibration("X2", directory=root)


if __name__ == "__main__":
    unittest.main()
