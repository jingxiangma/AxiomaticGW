"""Offline cubic transport tests in the complete energy-two F1 frame."""
from copy import deepcopy
from itertools import product
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import check_gkm_inputs as codec
import gkm_hirzebruch_two_cubic as cubic
import gkm_novikov_action as exchange
import gkm_semisimple_action as jet
from gkm_hirzebruch_two import DOUBLE, EXCEPTIONAL, RULING
from gkm_plane_primitive_calibration import DIRECTORY, ZERO, encoded, serialized


ARCHIVE = DIRECTORY / "gkm-hirzebruch-two-cubic.json"
SHA256 = "c2766a9e157da07b29e2b71c0191b244ba591bd7cf1ff2750d07768efa5636a1"
ORIGIN = (0, 0)


class HirzebruchTwoCubic(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = ARCHIVE.read_bytes()
        cls.source = jet.decode(cls.raw)
        cls.packet = cubic.check_native(cls.raw)
        cls.rows = exchange.read_rows(cls.packet["rows"], cls.packet["request"])

    def test_archive_extends_the_held_quadratic(self):
        self.assertEqual(jet.sha(self.raw), SHA256)
        self.assertEqual(serialized(cubic.calibration()), self.raw)
        self.assertEqual(self.packet["calibration_source"]["sha256"], SHA256)
        self.assertEqual(list(self.rows), [ORIGIN, EXCEPTIONAL, RULING, DOUBLE])
        lower = (DIRECTORY / "gkm-hirzebruch-two" / "X1.json").read_bytes()
        provenance = self.source["provenance"]
        self.assertEqual(provenance["proof_status"], "candidate_data")
        self.assertEqual(provenance["geometric_comparison"], "required")
        self.assertEqual(provenance["quadratic_source_sha256"], jet.sha(lower))
        old = jet.decode(lower)
        self.assertEqual(provenance["archives_sha256"], old["provenance"]["archives_sha256"])
        self.assertEqual(self.source["request"], {**old["request"], "order": 3})
        self.assertEqual([{**r, "r_matrix": r["r_matrix"][:3], "translation": r["translation"][:4]}
                          for r in self.source["rows"]], old["rows"])
        self.assertEqual(self.source["rows"][:2], cubic.primitive.calibration("X1")["rows"])

    def test_exceptional_square_fixes_the_cubic_diagonal(self):
        self.assertEqual(list(exchange.splits(DOUBLE)),
                         [(ORIGIN, DOUBLE), (EXCEPTIONAL, EXCEPTIONAL), (DOUBLE, ORIGIN)])
        # The first-order connection is the first moving basis coefficient
        # times the classical inverse. Only projector 3 contributes at index 1.
        forward = self.rows[EXCEPTIONAL][4]
        inverse = self.rows[ORIGIN][5]
        connection = sum(forward[1][l]*inverse[l][3] for l in range(4))
        inner = connection*self.rows[EXCEPTIONAL][2][3][3][1]
        self.assertNotEqual(inner, 0)
        self.assertEqual(2*self.rows[DOUBLE][2][3][1][1], inner)
        self.assertEqual(self.rows[RULING][2][3][1][1], 0)

    def test_mixed_gram_is_essential_while_translation_terms_cancel(self):
        # Extract the (1,3) entry of [z^3] R(-z)^t g R(z) by hand.
        def gram(a, b, c):
            return sum((-1)**k*self.rows[a][2][k][l][1]*self.rows[b][0][l]
                       * self.rows[c][2][3-k][l][3] for k in range(4) for l in range(4))

        z, e, d = ORIGIN, EXCEPTIONAL, DOUBLE
        # Group by (left loop times norm, right loop), as in gramPart.
        mixed = gram(z, e, e) + gram(e, z, e)
        exterior = gram(z, z, d) + gram(d, z, z) + gram(e, e, z) + gram(z, d, z)
        x, y = codec.character([1, 0]), codec.character([0, 1])
        numerator = x*x*x*x + 24*x*x*x*y + 290*x*x*y*y + 24*x*y*y*y + y*y*y*y
        self.assertEqual(mixed, (-1)*numerator / (144*x*x*y*jet.power(x + (-1)*y, 8)))
        self.assertNotEqual(mixed, 0)
        self.assertEqual(mixed + exterior, 0)
        _, _, r, t, _, _ = self.rows[e]
        first, second = (sum(r[k][1][j]*t[4-k][j] for j in range(4)) for k in (1, 2))
        self.assertNotEqual(first, 0)
        self.assertEqual(first + second, 0)

    def test_coherent_diagonal_omission_needs_next_commutator(self):
        # Supplying the forged packet as its own reference still passes the
        # unit and symplectic laws. The independent connection test rejects it.
        forged = deepcopy(self.source)
        row = forged["rows"][3]
        _, _, r, t, _, _ = self.rows[DOUBLE]
        row["r_matrix"][3][1][1] = encoded(ZERO)
        row["translation"][4][1] = encoded(t[4][1] + (-1)*r[3][1][1])
        raw = serialized(forged)
        packed = serialized(exchange.packet("X1", 3, 2, raw))
        exchange.check(packed, "X1", 3, 2, raw)
        with self.assertRaisesRegex(ValueError, r"Normalized equation fails at \(2, 0\), order 3"):
            cubic.check_native(raw)

    def test_self_adjoint_perturbation_fails_the_cubic_equation(self):
        # Choose a metric-self-adjoint correction supported only at 2E.
        # It preserves the truncated Gram identity at this odd order.
        forged = deepcopy(self.source)
        row = forged["rows"][3]
        inverse_norm = self.rows[ORIGIN][1]
        _, _, r, t, _, _ = self.rows[DOUBLE]
        for i, j in ((1, 3), (3, 1)):
            row["r_matrix"][3][i][j] = encoded(r[3][i][j] + inverse_norm[i])
            row["translation"][4][i] = encoded(t[4][i] + inverse_norm[i])
        raw = serialized(forged)
        packed = serialized(exchange.packet("X1", 3, 2, raw))
        exchange.check(packed, "X1", 3, 2, raw)
        with self.assertRaisesRegex(ValueError, r"Normalized equation fails at \(2, 0\), order 2"):
            cubic.check_native(raw)

    def test_independent_metric_and_translation_failures(self):
        for table, message in (("r_matrix", "Symplectic coefficient fails"),
                               ("translation", "Flat-unit coefficient fails")):
            forged = deepcopy(self.source)
            row = forged["rows"][3]
            if table == "r_matrix":
                row[table][3][1][3] = encoded(ZERO)
            else:
                row[table][4][1] = encoded(ZERO)
            with self.subTest(table=table), self.assertRaisesRegex(ValueError, message):
                cubic.check_native(serialized(forged))

    def test_equal_energy_swap_and_forged_provenance(self):
        forged = deepcopy(self.source)
        rows = forged["rows"]
        rows[2], rows[3] = rows[3], rows[2]
        with self.assertRaisesRegex(ValueError, "ordered effective frame"):
            cubic.check_native(serialized(forged))
        forged = deepcopy(self.source)
        forged["provenance"]["geometric_comparison"] = "proved"
        with self.assertRaisesRegex(ValueError, "cubic reconstruction"):
            cubic.check_native(serialized(forged))

    def test_lean_audits_bind_the_full_normalized_equation(self):
        from gkm_hirzebruch_two_cubic_binding import prepare

        source, [(owner, names)], receipt = prepare(self.raw, calibration_sha256=SHA256)
        self.assertEqual(receipt["classes"], self.source["request"]["classes"])
        self.assertEqual(len(names), 59)
        self.assertEqual(len(set(names) - set(exchange.audited_theorems(3))), 22)
        self.assertEqual(len(set(names)), len(names))
        self.assertCountEqual(re.findall(r"^#print axioms (.+)$", source, re.M),
                              [owner + "." + name for name in names])
        for name in ("normalized_connection", "normalized_diagonal", "double_diagonal",
                     "eigen_initial", "bernoulli_initial", "unique_loop",
                     "unique_translation", "unique_tensor", "marked_mod_top", "marked_mul_psi",
                     "marked_completion", "marked_descendant", "mixed_gram", "mixed_unit",
                     "double_separating", "marked_scalar_entry", "marked_scalar",
                     "marked_linear_entry", "marked_quadratic_entry"):
            self.assertIn(name, names)
            self.assertEqual(receipt[name], owner + "." + name)
            self.assertIn("#print axioms " + receipt[name] + "\n", source)
        self.assertIn("(D.energy p.1 : Coefficient) * P i t p.1 * Q t j p.2", source)
        self.assertIn("(eigen i p.1 - eigen j p.1) * R (k.val + 1) i j p.2", source)
        self.assertIn("HirzebruchTwoTransport.covariant connection R 3 i i b = 0", source)
        self.assertIn("HirzebruchTwoTransport.unique connection eigen R Y", source)
        self.assertIn("HirzebruchTwoTransport.translation_of_loop certified other", source)
        self.assertIn("HirzebruchTwoTransport.flatTensor_of_loop certified other", source)
        self.assertIn("(k : ℕ) (hk : k ≤ 4) (i : Fin 4) : T k i b = U k i b", source)
        self.assertIn("frameCertified.flatTensor other b hb genus Z", source)
        self.assertIn("HirzebruchTwoMarkedWeights.entry P inverseNorm R T j d =", source)
        self.assertIn("HirzebruchTwoMarkedWeights.weights (Pi.single j 1) d", source)
        with self.assertRaisesRegex(ValueError, "Wrong calibration digest"):
            prepare(self.raw, calibration_sha256="0" * 64)

    def test_marked_ancestor_uses_submitted_tensor_and_positive_power(self):
        from gkm_hirzebruch_two_cubic_binding import prepare

        source, _, _ = prepare(self.raw, calibration_sha256=SHA256)
        marked = source.split("\nsection Marked\n", 1)[1].split("\nend Marked\n", 1)[0]
        self.assertIn("Certified D 2 N norm inverseNorm Y U) (hn : 3 ≤ N)", marked)
        self.assertIn("(b : X.Curve) (hb : b ∈ D.bounded 2)", marked)
        self.assertIn("(Z : StrataRealization C 2 (Fin 1)) (a : Fin 1 → Fin 4 → Coefficient)", marked)
        quotient, product = marked.split("theorem marked_mod_top ", 1)[1].split("theorem marked_mul_psi ")
        product = product.split("theorem marked_completion ", 1)[0]
        submitted = "frameCertified.flatTensor certified b hb 2 Z a"
        other = "frameCertified.flatTensor other b hb 2 Z a"
        top = "((C.H 2 (Fin 1)).degree 4).mkQ"
        psi = "ψ.monomial 2 _ (GenusTwoLocalizationClass.stable 1) (fun _ ↦ r)"
        self.assertIn(f"{top} ({submitted}) = {top} ({other}) :=", " ".join(quotient.split()))
        self.assertIn("(r : ℕ) (hr : 0 < r)", product)
        self.assertIn(f"{submitted} * {psi} = {other} * {psi} :=", " ".join(product.split()))
        for name, proof in (("marked_mod_top", quotient), ("marked_mul_psi", product)):
            self.assertIn(f"HirzebruchTwoTransport.{name} frameCertified certified other hn", proof)
            self.assertIn("conn0 simple normalized_connection normalized_diagonal hy hd", proof)
            self.assertIn("(bernoulli_initial n h i j).trans (hy0 n h i j).symm", proof)

    def test_marked_scalar_uses_the_moving_inverse_metric_and_the_interior_split(self):
        from gkm_hirzebruch_two_cubic_binding import prepare

        def contribution(left, right, column):
            inverse = self.rows[left][1]
            forward = self.rows[right][4]
            return sum(inverse[i] * forward[i][column] for i in range(4))

        x, y = codec.character([1, 0]), codec.character([0, 1])
        expected = [-1, 0, -3 * (x + y), 0]
        for j, value in enumerate(expected):
            self.assertEqual(sum(contribution(b, c, j) for b, c in exchange.splits(DOUBLE)), value)
        self.assertNotEqual(contribution(EXCEPTIONAL, EXCEPTIONAL, 2), 0)
        source, _, _ = prepare(self.raw, calibration_sha256=SHA256)
        self.assertIn("import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedScalar\n", source)
        entry, scalar = source.split("theorem marked_scalar_entry ", 1)[1].split(
            "section Marked", 1)[0].split("theorem marked_scalar ", 1)
        self.assertIn("HirzebruchTwoMarkedScalar.entry P inverseNorm j", entry)
        self.assertIn("inverseNorm i b1 * P i j b1", entry)
        self.assertIn("frameCertified.flatTensor certified ![2, 0] HirzebruchTwoWindow.double_mem", scalar)
        self.assertIn("(fun _ ↦ a)) = -a 0 - 3 * (x + y) * a 2", scalar)
        self.assertIn("scalar_of_entries certified frameCertified Z D₀ hfund marked_scalar_entry a", scalar)

    def test_marked_linear_entries_use_all_ordered_triple_placements(self):
        placements = [q for q in product(self.rows, repeat=3) if tuple(map(sum, zip(*q))) == DOUBLE]
        interior = [q for q in placements if q.count(EXCEPTIONAL) == 2]
        self.assertEqual(len(placements), 6)
        self.assertEqual(len(interior), 3)

        def contribution(left, middle, right, j):
            h = self.rows[left][1]
            r, t = self.rows[middle][2][1], self.rows[middle][3][2]
            p = self.rows[right][4]
            colors = range(4)
            # ψ, κ, loop (including the flag swap), separating divisor.
            return (-1 * sum(h[i] * r[i][k] * p[k][j] for i in colors for k in colors),
                    sum(h[i] * t[i] * p[i][j] for i in colors),
                    sum(h[i] * r[i][i] * p[i][j] for i in colors) / 2,
                    sum(h[i] * r[k][i] * p[i][j] for i in colors for k in colors))

        x, y = codec.character([1, 0]), codec.character([0, 1])
        for j in range(4):
            a0, a2 = int(j == 0), int(j == 2)
            numerator = 4 * (x + y) * a0 + (x * x + 6 * x * y + y * y) * a2
            b = x * y * numerator / (12 * jet.power(x + (-1) * y, 4))
            expected = (10 * b, a2 + (-10) * b, b, 14 * b)
            parts = {q: contribution(*q, j) for q in placements}
            for d, target in enumerate(expected):
                with self.subTest(column=j, divisor=d):
                    self.assertEqual(sum(v[d] for v in parts.values()), target)
                    if j == 2:
                        endpoints = sum(v[d] for q, v in parts.items() if DOUBLE in q)
                        self.assertNotEqual(endpoints, target)
            if j == 2:
                for q in interior:
                    self.assertNotEqual(parts[q][0], 0, q)

    def test_quadratic_source_binds_all_seventeen_columns_on_each_basis_state(self):
        from gkm_hirzebruch_two_cubic_binding import prepare, quadratic_source

        source, _, _ = prepare(self.raw, calibration_sha256=SHA256)
        fragment = quadratic_source()
        self.assertEqual(source.count(fragment), 1)
        for module in ("HirzebruchTwoMarkedJetQuadratic", "HirzebruchTwoMarkedQuadraticWeights"):
            self.assertIn("import AxiomaticGW.GKM.Fixtures." + module + "\n", source)
        private, public = fragment.split("theorem marked_quadratic_entry ", 1)
        self.assertIn("HirzebruchTwoWindow.TwoMarked.mul_double", private)
        self.assertIn("show (![2, 0] : X.Curve) = b3 from rfl", private)
        self.assertIn("show (![1, 0] : X.Curve) = b1 from rfl", private)
        entry = "HirzebruchTwoMarkedJetQuadratic.entry P inverseNorm R T j"
        target = "HirzebruchTwoMarkedQuadraticWeights.weights (Pi.single j 1)"
        self.assertEqual(private.count("private theorem marked_column_"), 17)
        normalized = " ".join(private.split())
        for d in range(17):
            with self.subTest(column=d):
                self.assertIn(f"private theorem marked_column_{d} (j : Fin 4) : "
                              f"{entry} {d} = {target} {d} := by fin_cases j", normalized)
        header, cases = public.split("fin_cases d")
        self.assertEqual(" ".join(header.split()),
                         f"(j : Fin 4) (d : Fin 17) : {entry} d = {target} d := by")
        self.assertEqual([line.strip() for line in cases.splitlines() if line.strip()],
                         [f"· exact marked_column_{d} j" for d in range(17)])

    def test_quadratic_audit_for_another_packet_cannot_authorize_publication(self):
        from gkm_hirzebruch_two_cubic_binding import prepare, replay

        # Keep the audit count and theorem names intact but change the owner of one proof.
        _, [(owner, names)], receipt = prepare(self.raw, calibration_sha256=SHA256)
        log = "".join(f"'{owner}.{name}' depends on axioms: [propext]\n" for name in names)
        claim = receipt["marked_quadratic_entry"]
        forged = log.replace(claim, "Other.marked_quadratic_entry")
        run = subprocess.CompletedProcess([], 0, stdout=forged)
        with tempfile.TemporaryDirectory() as tmp, \
                patch("gkm_packet_descendant.replay_lean", return_value=run):
            output = Path(tmp) / "Cubic.lean"
            with self.assertRaisesRegex(ValueError, "Missing axiom audit") as failure:
                replay(self.raw, output, calibration_sha256=SHA256)
            self.assertIn(claim, str(failure.exception))
            self.assertFalse(output.exists())

    def test_marked_completion_preserves_the_unpaired_tail_and_full_curve(self):
        from gkm_hirzebruch_two_cubic_binding import prepare

        source, _, _ = prepare(self.raw, calibration_sha256=SHA256)
        marked = source.split("theorem marked_completion ", 1)[1].split("end Marked", 1)[0]
        comparison, evaluation = marked.split("theorem marked_descendant ", 1)
        for name, proof in (("completed_eq_full", comparison), ("integrate_completed", evaluation)):
            self.assertIn("(r : ℕ) (hr : 0 < r)", proof)
            self.assertIn("HirzebruchTwoMarkedPacket.completed frameCertified certified Z ψ v r", proof)
            self.assertIn("HirzebruchTwoMarkedPacket.tail frameCertified other Z v (r-1)", proof)
            self.assertIn(f"HirzebruchTwoMarkedPacket.{name} frameCertified other Z ψ v certified hn", proof)
            self.assertIn("conn0 simple normalized_connection normalized_diagonal hy hd", proof)
        self.assertIn("HirzebruchTwoMarkedPacket.full frameCertified other Z ψ v r", comparison)
        self.assertIn("(enough : StableArity.dimension 2 (Fin 1) ≤ N)", evaluation)
        self.assertIn("PacketDescendant.descendant frameCertified other", evaluation)
        self.assertIn("allCalibration enough ![2, 0] HirzebruchTwoWindow.double_mem", evaluation)
        self.assertIn("(fun _ ↦ r) (fun _ ↦ v)", evaluation)

    def test_cli_round_trip_and_replay_alias(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "X1.json"

            def run(command, *options):
                return subprocess.run([sys.executable, "-B", "-W", "error", cubic.__file__,
                                       command, str(path), *options], capture_output=True, text=True)

            for command in ("export", "check"):
                result = run(command)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn(SHA256, result.stdout)
                self.assertEqual(path.read_bytes(), self.raw)
            result = run("replay", "--output", str(path))
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("distinct calibration and Lean paths", result.stderr)
            self.assertEqual(path.read_bytes(), self.raw)
            output = Path(folder) / "Cubic.lean"
            result = run("replay", "--output", str(output), "--calibration-sha256", "0"*64)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("Wrong calibration digest", result.stderr)
            self.assertFalse(output.exists())


if __name__ == "__main__":
    unittest.main()
