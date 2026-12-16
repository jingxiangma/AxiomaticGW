"""Regress the F1 energy-two calibration with exact torus characters."""
import copy
from itertools import product
from pathlib import Path
import tempfile
import unittest

import gkm_hirzebruch_two as f1
import gkm_hirzebruch_two_binding as proof
from gkm_plane_primitive_calibration import ZERO, encoded, reduced, serialized


class HirzebruchTwo(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = (f1.DIRECTORY / f1.FOLDER / "X1.json").read_bytes()
        cls.report = f1.check_native(cls.raw)
        cls.frame, cls.pin = f1.jet.frame_request("X1")
        cls.rows = f1.exchange.read_rows(cls.report["rows"], cls.report["request"])

    def test_extension_preserves_first_window(self):
        first = (f1.DIRECTORY / "gkm-primitive-quadratic" / "X1.json").read_bytes()
        self.assertEqual(self.report["rows"][:2], f1.jet.decode(first)["rows"])
        self.assertEqual(f1.jet.decode(self.raw)["provenance"]["first_window_sha256"], f1.jet.sha(first))
        self.assertEqual(list(self.rows), [(0, 0), (1, 0), (0, 1), (2, 0)])
        self.assertEqual(len(list(f1.exchange.splits(f1.RULING))), 2)
        self.assertEqual(len(list(f1.exchange.splits(f1.DOUBLE))), 3)
        self.assertEqual(self.rows[f1.RULING][2][1][1][1], 0)
        self.assertNotEqual(self.rows[f1.DOUBLE][2][1][1][1], 0)

    def test_divisor_connection(self):
        """Independently check the QDE in the full frame, including the two diagonals."""
        idx = range(4)
        weights = self.frame["energy_weights"]
        chi = [sum(map(f1.codec.character, pair)) for pair in self.frame["tangent_characters"]]
        flat = f1.codec.matrix(self.frame["fixedpoint_to_basis"], 4)
        divisor = [reduced(sum(row[j] * chi[j] for j in idx)) for row in flat]

        def degree(b):
            return sum(x*w for x, w in zip(b, weights))

        # U = diag(P c1), H = (delta P) Q with Q the inverse of the moving
        # frame P. The derivative uses the anticanonical degree of each class.
        u, connection = {}, {}
        for b, row in self.rows.items():
            u[b] = [reduced(sum(r[j]*divisor[j] for j in idx)) for r in row[4]]
            connection[b] = f1.blowup.matrix(idx, lambda i, j: reduced(sum(
                degree(a)*self.rows[a][4][i][l]*self.rows[c][5][l][j]
                for a, c in f1.exchange.splits(b) for l in idx)))
        for b, k, i, j in product(self.rows, range(3), idx, idx):
            if k == 2 and i != j:
                continue  # Only the diagonal of [U, R_3] is known.
            lhs = rhs = ZERO
            for a, c in f1.exchange.splits(b):
                r = self.rows[c][2]
                if i != j:
                    lhs += (u[a][i] + (-1)*u[a][j])*r[k+1][i][j]
                h = connection[a]
                rhs += r[k][i][j]*h[j][j] + (-1)*sum(h[i][l]*r[k][l][j] for l in idx)
            rhs += degree(b)*self.rows[b][2][k][i][j]
            self.assertEqual(lhs, rhs, (b, k, i, j))

    def test_reject_swapped_equal_energy_rows_and_forged_provenance(self):
        for change in ("swap", "omit", "origin"):
            held = f1.jet.decode(self.raw)
            rows = held["rows"]
            if change == "swap":
                rows[2], rows[3] = rows[3], rows[2]
            elif change == "omit":
                rows.pop()
            else:
                held["provenance"]["geometric_comparison"] = "proved"
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "reconstruction"):
                proof.certificate_source(serialized(held))

    def test_missing_exceptional_square_fails_unit(self):
        # Omitting the mixed R1[E] T2[E] term must fail even if the modified
        # calibration itself is supplied as the source of the packet.
        jet = f1.jet.decode(self.raw)
        _, _, r, t, _, _ = self.rows[f1.EXCEPTIONAL]
        omitted = sum(r[1][1][j]*t[2][j] for j in range(4))
        self.assertNotEqual(omitted, 0)
        jet["rows"][3]["translation"][3][1] = encoded(self.rows[f1.DOUBLE][3][3][1] + omitted)
        raw = serialized(jet)
        packet = serialized(f1.exchange.packet("X1", 2, 2, raw))
        with self.assertRaisesRegex(ValueError, r"Flat-unit coefficient fails at \(2, 0\)"):
            f1.exchange.check(packet, "X1", 2, 2, raw)

    def test_double_not_a_generator(self):
        tables, _ = f1.evidence(f1.DIRECTORY, self.frame, self.pin)
        with self.assertRaisesRegex(ValueError, "indecomposable"):
            f1.blowup.primitive_row(f1.DOUBLE, self.frame, tables, None, None, None, None)

    def test_changed_native_values(self):
        tables, _ = f1.evidence(f1.DIRECTORY, self.frame, self.pin)
        two = f1.blowup.primary_matrix(f1.DOUBLE, self.frame, tables)
        cubics, primaries = ([r for r in tables[key] if tuple(r["class"]) == f1.DOUBLE]
                             for key in ("three_point", "elliptic"))
        for role in ("cubic", "primary"):
            c, p = copy.deepcopy((cubics, primaries))
            selected = c if role == "cubic" else p
            selected[0]["equivariant"]["numerator"] = [[[0, 0], [1, 1]]]
            with self.subTest(role=role), self.assertRaisesRegex(ValueError, "disagrees"):
                f1.double_exceptional(self.frame, self.report["rows"][1], two, c, p)

    def test_archives_are_bound_before_reading_values(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            (folder / f1.FOLDER).mkdir()
            for name in f1.blowup.EVIDENCE.values():
                (folder / name).symlink_to(f1.DIRECTORY / name)
            for name, _ in f1.ARCHIVES:
                (folder / f1.FOLDER / name).write_bytes(b"{}")
            with self.assertRaisesRegex(ValueError, "Changed 2E"):
                f1.calibration(folder)

    def test_lean_source(self):
        source, ns = proof.certificate_source(self.raw)
        self.assertIn("f (b0, b3) + f (b1, b1) + f (b3, b0)", source)
        self.assertIn("GeneratorProjection.surfaceClass_agree", source)
        self.assertIn("GeneratorProjection.Native X d norm inverseNorm P R", source)
        for name in (*f1.exchange.audited_theorems(2), *proof.AUDITS):
            self.assertIn("#print axioms " + ns + "." + name, source)


if __name__ == "__main__":
    unittest.main()
