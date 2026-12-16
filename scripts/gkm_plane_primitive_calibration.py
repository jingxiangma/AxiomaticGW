#!/usr/bin/env python3
"""Derive the plane's first positive Novikov jet from pinned native correlator exports.

Use the primary two-point operator for the off-diagonal loop, the three-point
product for the moving projectors, and the elliptic primary graph comparison
for the diagonal.  The independent v2 checker tests their joint compatibility.

    python3 scripts/gkm_plane_primitive_calibration.py export line.json
    python3 scripts/gkm_plane_primitive_calibration.py replay line.json --output Line.lean

Add --producer PATH under the pinned Sage Python to rerun the 22 integrations.
The replay proves the bounded algebra and the identification with the project's
elliptic graph formula. Identifying this formula with geometric localization
on stable maps is a mathematical input to the interpretation.
"""
import argparse
import tempfile
from itertools import combinations_with_replacement, product
import json
from pathlib import Path

import check_gkm_inputs as codec
import gkm_novikov_action as exchange
import gkm_plane_primitive_queries as native_queries
import gkm_semisimple_action as jet


DIRECTORY = Path(__file__).resolve().parents[1] / "environments"
TARGET, ORDER, ENERGY = "X0", 1, 3
INDICES = range(3)
ZERO, ONE = jet.RF.constant(0), jet.RF.constant(1)
EVIDENCE = {
    "two_point": "gkm-first-calibration-comparison.json",
    "three_point": "gkm-small-quantum-generators.json",
    "elliptic": "gkm-elliptic-primitive.json",
}


def quotient(poly, divisor):
    """Exact division by a monic plane character in lexicographic monomial order."""
    lead = max(divisor)
    rem, result = dict(poly), {}
    while rem:
        top = max(rem)
        power = tuple(a - b for a, b in zip(top, lead))
        if min(power) < 0:
            return None
        c = rem[top]
        result[power] = c
        rem = codec.add_polynomials(rem, codec.multiply_polynomials({power: -c}, divisor))
    return result


def reduced(value):
    """Cancel the three possible tangent-character factors for the plane."""
    if value == 0:
        return ZERO
    num, den = value.numerator, value.denominator
    for fac in ({(1, 0): 1}, {(0, 1): 1}, {(1, 0): 1, (0, 1): -1}):
        while (d := quotient(den, fac)) is not None and (n := quotient(num, fac)) is not None:
            num, den = n, d
    c = den[max(den)]
    return jet.RF({p: a/c for p, a in num.items()}, {p: a/c for p, a in den.items()})


def native_scalar(value):
    codec.require(set(value) == {"numerator", "denominator"}, "Malformed native field element")
    return jet.RF(codec.polynomial(value["numerator"]), codec.polynomial(value["denominator"]))


def matrix(f):
    return [[f(i, j) for j in INDICES] for i in INDICES]


def matmul(a, b):
    return matrix(lambda i, j: reduced(sum(a[i][k] * b[k][j] for k in INDICES)))


def encoded(value):
    if isinstance(value, list):
        return [encoded(item) for item in value]
    return jet.encode(reduced(value))


def calibration(directory=DIRECTORY, producer=None):
    frame, pin = jet.frame_request(TARGET)
    req = exchange.request(TARGET, ORDER, ENERGY)
    labels = frame["basis"]
    codec.require(req["classes"] == [[0], [1]] and labels == ["unit", "H", "pt"],
                  "Unexpected degree or marked-state frame")
    hashes, cases = {}, {}
    for role, name in EVIDENCE.items():
        data = (directory / name).read_bytes()
        archive = jet.decode(data)
        codec.require(archive["source"] == pin["producer"] and archive["environment"] == pin["environment"]
                      and archive["input_sha256"] == pin["state_bundle_sha256"],
                      "Mismatched native evidence for " + role)
        hashes[name] = jet.sha(data)
        cases[role] = [r for r in archive["cases"] if r["target"] == TARGET and r["class"] == [1]]

    two = [r for r in cases["two_point"] if r["inverse_loop_power"] == 1]
    codec.require(len(two) == 1 and two[0]["basis"] == labels and two[0]["energy"] == ENERGY
                  and two[0]["tail_psi_power"] == 0, "Missing native primary paired matrix")
    paired = matrix(lambda i, j: native_scalar(two[0]["paired_equivariant"][i][j]))
    triple = {}
    for r in cases["three_point"]:
        key = tuple(labels.index(s) for s in r["labels"])
        codec.require(r["genus"] == 0 and r["powers"] == [0, 0, 0] and key not in triple,
                      "Malformed native three-point query")
        triple[key] = native_scalar(r["equivariant"])
    codec.require(set(triple) == set(combinations_with_replacement(INDICES, 3)), "Incomplete cubic tensor")
    primary = [r for r in cases["elliptic"] if r["powers"] == [0]]
    codec.require(len(primary) == 3 and sorted(r["labels"] for r in primary) == sorted([s] for s in labels)
                  and all(r["genus"] == 1 and native_scalar(r["equivariant"]) == 0 for r in primary),
                  "The three elliptic basis primaries must select the zero diagonal")

    if producer is not None:
        from gkm_report_cli import explore_report
        # Run the exact independent integrations in fresh, offline, pinned Sage processes.
        # The paired two-point table keeps both orders; the cubic archive is symmetric.
        expected = {(0, (labels[i], labels[j])): paired[i][j] for i, j in product(INDICES, repeat=2)}
        expected.update({(0, tuple(labels[i] for i in indices)): v for indices, v in triple.items()})
        expected.update({(1, (s,)): ZERO for s in labels})
        for genus in (0, 1):
            queries = {k: [] for k in exchange.GENERATORS}
            queries[TARGET] = [([1], [0]*len(names), names) for g, names in expected if g == genus]
            rows = jet.decode(explore_report(producer, queries, genus, "plane_primitive_calibration"))["cases"]
            codec.require(len(rows) == len(queries[TARGET]), "Incomplete native integration")
            for r, (_, powers, names) in zip(rows, queries[TARGET]):
                codec.require((r["target"], r["genus"], r["class"], r["powers"], r["labels"]) ==
                              (TARGET, genus, [1], powers, list(names)) and
                              native_scalar(r["equivariant"]) == expected[genus, names],
                              "Live localization disagrees with the pinned primitive evidence")

    b = codec.matrix(frame["basis_to_fixedpoint"], 3)
    q = codec.matrix(frame["fixedpoint_to_basis"], 3)
    e = [jet.RF.from_json(v) for v in frame["euler"]]
    tangent = frame["tangent_characters"]
    chi = [sum(codec.character(w) for w in weights) for weights in tangent]
    paired_fixed = matmul([list(col) for col in zip(*q)], matmul(paired, q))

    def moving_entry(i, j):
        # <delta_i, mu_1(delta_j,delta_j)> gives M_ii/e_i or -M_ij/e_i.
        value = sum(reduced(q[a][i] * q[b_][j] * q[c][j] * triple[tuple(sorted((a, b_, c)))])
                    for a, b_, c in product(INDICES, repeat=3))
        return reduced((1 if i == j else -1) * e[i] * value)

    moving = matrix(moving_entry)
    loop = matrix(lambda i, j: ZERO)
    for i, j in product(INDICES, repeat=2):
        if i == j:
            continue
        gap = reduced((chi[i] + (-1)*chi[j]) / ENERGY)
        operator = reduced(e[i] * paired_fixed[i][j])
        codec.require(gap != 0 and gap * moving[i][j] == operator,
                      "Native divisor equation disagrees with the cubic fixed-point spectrum")
        loop[i][j] = reduced((-1)*operator / (gap*gap))
    codec.require(all(sum(row) == 0 for row in moving), "The infinitesimal unit moved")
    gram = [reduced((-2)*moving[i][i]/e[i]) for i in INDICES]
    inverse = [reduced(2*e[i]*moving[i][i]) for i in INDICES]
    classical = {"class": [0], "metric": encoded([ONE/v for v in e]), "inverse_metric": encoded(e),
                 **jet.classical_jet(tangent, ORDER), "surface_to_projector": encoded(b),
                 "projector_to_surface": encoded(q)}
    square_zero = matrix(lambda _i, _j: ZERO)
    zero_vector = [ZERO]*3
    primitive = {"class": [1], "metric": encoded(gram), "inverse_metric": encoded(inverse),
                 "r_matrix": encoded([square_zero, loop]),
                 "translation": encoded([zero_vector, zero_vector, [sum(row) for row in loop]]),
                 "surface_to_projector": encoded(matmul(moving, b)),
                 "projector_to_surface": encoded(matmul(q, matrix(lambda i, j: (-1)*moving[i][j])))}
    return {"request": req, "rows": [classical, primitive],
            "provenance": {"method": "plane_line_primary_cubic_elliptic_v1", "archives_sha256": hashes,
                           "elliptic_diagonal": "PrimitiveEllipticReplay.Plane.Generator0.diagonal_iff"}}


def serialized(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()


AUDITS = "raw_frame inverse_frame forward_frame_line inverse_frame_line metric inverse_metric loop_constant loop_line flat_unit elliptic_diagonal".split()


def lean_source(source):
    """Bind the exchanged fractions to the independently formalized local graph data."""
    from export_gkm_certificate import polynomial_text, rational_text, matrix as lean_matrix, vector
    constants, line = source["rows"]
    dnames = {}
    declarations = []

    def scalar(value):
        num, den = value["numerator"], value["denominator"]
        n = polynomial_text(num)
        if den == [[[0, 0], [1, 1]]]:
            return "(" + n + ")"
        key = json.dumps(den)
        if key not in dnames:
            ident = "den" + str(len(dnames))
            dnames[key] = ident
            polynomial = codec.polynomial(den)
            factors = []
            for f, label in (({(1, 0): 1}, "x"), ({(0, 1): 1}, "y"),
                             ({(1, 0): 1, (0, 1): -1}, "(x-y)")):
                k = 0
                while (q := quotient(polynomial, f)) is not None:
                    polynomial = q
                    k += 1
                if k:
                    factors.append(label if k == 1 else f"{label}^{k}")
            codec.require(set(polynomial) == {(0, 0)}, "Unexpected denominator in plane jet")
            co = polynomial[(0, 0)]
            if co != 1:
                factors.insert(0, "(" + rational_text(co) + ")")
            factored = "*".join(factors) or "1"
            declarations.extend([f"private def {ident} : K := {polynomial_text(den)}",
                                 f"private theorem {ident}_eq : {ident} = {factored} := by unfold {ident}; ring"])
        return f"({n})/({dnames[key]})"

    tables = []
    def table(name, values, is_matrix):
        if is_matrix:
            rhs = lean_matrix([[scalar(v) for v in row] for row in values])
            ty = "Matrix (Fin 3) (Fin 3) K"
        else:
            rhs, ty = vector([scalar(v) for v in values]), "Fin 3 → K"
        tables.append(f"def {name} : {ty} := {rhs}")

    for n, r in enumerate((constants, line)):
        for ident, key in (("P","surface_to_projector"), ("Q","projector_to_surface")):
            table(f"{ident}{n}", r[key], True)
        for ident, key in (("G","metric"), ("H","inverse_metric")):
            table(f"{ident}{n}", r[key], False)
        table("L"+str(n), r["r_matrix"][1], True)
        table("T"+str(n), r["translation"][2], False)

    body = """
import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticReplay
import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticWeights

namespace AxiomaticGW.GKM.PlanePrimitiveCalibration
open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration FirstOrderFixedPoints Matrix
noncomputable section
set_option maxHeartbeats 2000000
abbrev K := Coefficient
abbrev S := PlaneQuantumPairs.presentation

DECLARATIONS

TABLES

def M : Matrix (Fin 3) (Fin 3) K :=
  fun i j ↦ changeOfBasis (request .plane).euler (presentation .plane).pairs (presentation .plane).weights
    0 (Pi.single j 1) i

private theorem simple_gap (i j : Fin 3) : gap .plane 0 i j = (![0,-y,-x] : Fin 3 → K) i - (![0,-y,-x] : Fin 3 → K) j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [gap, request, SurfaceFrames.Plane.request, energy, EquivariantCalibrationData.Plane.energy,
      Matrix.cons_val_two] <;> ring

local macro "plane_arith" : tactic => `(tactic|
  ((try simp only [simple_gap, Matrix.neg_apply, Matrix.mul_apply]) <;> simp +decide [TABLE_NAMES, DEN_EQ, M, S, PlaneQuantumPairs.presentation, PlaneQuantumPairs.pairs,
      PlaneQuantumPairs.weights, changeOfBasis, FirstOrderFixedPoints.Pair.diff, Pi.single_apply,
      request, presentation, SurfaceFrames.Plane.request, gap, energy, EquivariantCalibrationData.Plane.energy,
      Fin.sum_univ_three, Matrix.cons_val_two, Matrix.mul_apply, EllipticClassicalDiagonal.diagonal] <;>
    field_simp [x_ne_zero, y_ne_zero, x_sub_y_ne_zero, y_sub_x_ne_zero] <;> ring_nf <;>
    field_simp [x_ne_zero, y_ne_zero, x_sub_y_ne_zero, y_sub_x_ne_zero] <;> ring))

theorem raw_frame : P0 = S.request.restrictions := by
  funext i j; fin_cases i <;> fin_cases j <;> plane_arith

theorem inverse_frame : Q0 = S.tables.inverse := by
  have h : Q0 * P0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> plane_arith
  have hP := S.accepted.restrictions_inverse
  rw [S.accepted.restrictions_eq] at hP
  rw [← raw_frame] at hP
  calc Q0 = Q0 * 1 := (mul_one _).symm
       _ = Q0 * (P0 * S.tables.inverse) := by rw [hP]
       _ = S.tables.inverse := by rw [← mul_assoc, h, one_mul]

theorem forward_frame_line : P1 = M * P0 := by
  ext i j; fin_cases i <;> fin_cases j <;> plane_arith

theorem inverse_frame_line : Q1 = -(Q0 * M) := by
  ext i j; fin_cases i <;> fin_cases j <;> plane_arith

theorem metric (i : Fin 3) :
    G0 i = (norm S.request.euler S.pairs S.weights i).fst ∧
    G1 i = (norm S.request.euler S.pairs S.weights i).snd 0 := by
  fin_cases i <;> constructor <;> simp only [FirstOrderFixedPoints.norm,
    TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk] <;> plane_arith

theorem inverse_metric (i : Fin 3) :
    H0 i = (inverseNorm S.request.euler S.pairs S.weights i).fst ∧
    H1 i = (inverseNorm S.request.euler S.pairs S.weights i).snd 0 := by
  fin_cases i <;> constructor <;> simp only [inverseNorm, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk] <;> plane_arith

private theorem offDiagonal_moving (i j : Fin 3) (h : i ≠ j) :
    PrimitiveLoopTranslation.offDiagonal .plane 0 i j = -M i j / gap .plane 0 i j := by
  have ht := (projector_transition .plane 0 i j h).2
  rw [projector_coefficient, Pi.neg_apply] at ht
  simpa only [M, PrimitiveLoopTranslation.offDiagonal, if_neg h] using ht

theorem loop_constant (i j : Fin 3) :
    L0 i j = (PrimitiveElliptic.linearMatrix .plane 0 i j).fst := by
  rw [PrimitiveElliptic.linear_constant]
  fin_cases i <;> fin_cases j <;> plane_arith

theorem loop_line (i j : Fin 3) :
    L1 i j = (PrimitiveElliptic.linearMatrix .plane 0 i j).snd 0 := by
  rw [PrimitiveElliptic.linear_coefficient]
  change L1 i j = (PrimitiveLoopTranslation.offDiagonal .plane 0 + diagonal (0 : Fin 3 → K)) i j
  rw [Matrix.add_apply]
  by_cases h : i = j
  · subst j
    rw [diagonal_apply_eq]
    simp only [PrimitiveLoopTranslation.offDiagonal, Pi.zero_apply, add_zero]
    fin_cases i <;> plane_arith
  · rw [diagonal_apply_ne _ h, add_zero, offDiagonal_moving i j h]
    fin_cases i <;> fin_cases j <;> first | contradiction | plane_arith

theorem flat_unit (i : Fin 3) : T0 i = (L0 *ᵥ 1) i ∧ T1 i = (L1 *ᵥ 1) i := by
  fin_cases i <;> constructor <;> simp only [mulVec, dotProduct, Pi.one_apply, mul_one] <;> plane_arith

/-- Matching the independently exported genus-one basis primaries in the graph formula
selects exactly the diagonal used in the linear loop. -/
theorem elliptic_diagonal : type_of% PrimitiveEllipticReplay.Plane.Generator0.diagonal_iff := PrimitiveEllipticReplay.Plane.Generator0.diagonal_iff

PRINT_AXIOMS
end
end AxiomaticGW.GKM.PlanePrimitiveCalibration
""".strip()
    return (body.replace("DECLARATIONS", "\n".join(declarations)).replace("TABLES", "\n\n".join(tables))
            .replace("TABLE_NAMES", ", ".join(t.split()[1] for t in tables))
            .replace("DEN_EQ", ", ".join(x + "_eq" for x in dnames.values()))
            .replace("PRINT_AXIOMS", "\n".join("#print axioms " + n for n in AUDITS)) + "\n")


def certified_source(calibration_data, report, raw, *, native_import=None):
    """Include both proofs and identify each imported public coefficient with its native table."""
    native = lean_source(calibration_data)
    imports, native = native.split("namespace AxiomaticGW.GKM.PlanePrimitiveCalibration", 1)
    action, prefix = exchange.lean_source(report, raw)
    namespace = "AxiomaticGW.GKM.PlanePrimitiveCalibration"
    clauses = []
    for n in (0, 1):
        for entry, table in (("P i j", "P"), ("Q i j", "Q"), ("R 1 i j", "L"),
                             ("norm i", "G"), ("inverseNorm i", "H"), ("T 2 i", "T")):
            idx = "i j" if "j" in entry else "i"
            clauses.append(f"{prefix}.{entry} {prefix}.b{n} = {table}{n} {idx}")
    simp = ", ".join(prefix + "." + name for name in
                     ("P", "Q", "R", "T", "norm", "inverseNorm", "select", "which0", "which1"))
    binding = (f"namespace {namespace}\n"
               f"theorem exchanged_coefficients (i j : Fin 3) :\n    " + " ∧\n    ".join(clauses) +
               " := by\n  refine ⟨" + ", ".join(["?_"]*len(clauses)) + "⟩ <;>\n" +
               "    simp only [" + simp + "] <;> fin_cases i <;> fin_cases j <;> rfl\n"
               f"#print axioms {namespace}.exchanged_coefficients\nend {namespace}\n")
    binding += native_queries.comparison_source(prefix)
    if native_import is not None:
        return native_queries.IMPORTS + f"import {native_import}\n" + action + "\n" + binding, prefix
    return native_queries.IMPORTS + imports + action + "\nnamespace " + namespace + native + "\n" + binding, prefix


def check_native(raw, expected):
    codec.require(exchange.same(jet.decode(raw), expected),
                  "The submitted calibration differs from native evidence")
    packet = serialized(exchange.packet(TARGET, ORDER, ENERGY, raw))
    return exchange.check(packet, TARGET, ORDER, ENERGY, raw)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("export", "check", "lean-source", "replay"))
    parser.add_argument("calibration", type=Path)
    parser.add_argument("--output", type=Path, help="Destination for the combined Lean certificate")
    parser.add_argument("--producer", type=Path, help="Recompute all 22 exact integrals in the pinned Sage environment")
    args = parser.parse_args()
    if (args.command in ("lean-source", "replay")) != (args.output is not None):
        parser.error("lean-source and replay require --output")
    expected = calibration(producer=args.producer)
    raw = serialized(expected) if args.command == "export" else args.calibration.read_bytes()
    exchange_report = check_native(raw, expected)
    if args.command == "export":
        args.calibration.write_bytes(raw)
    if args.command in ("lean-source", "replay"):
        source, packet_prefix = certified_source(expected, exchange_report, raw)
        if args.command == "replay":
            from gw_query import checked_axioms, replay_lean
            with tempfile.TemporaryDirectory(prefix="gw-plane-primitive-") as tmp:
                path = Path(tmp) / "Provenance.lean"
                path.write_text(source)
                result = replay_lean(path)
                codec.require(result.returncode == 0 and "sorryAx" not in result.stdout,
                              "Native coefficient theorem failed.\n" + result.stdout[-4000:])
                for name in (*exchange.audited_theorems(ORDER), *native_queries.AUDITED):
                    checked_axioms(result.stdout, packet_prefix + "." + name)
                for name in (*AUDITS, "exchanged_coefficients"):
                    checked_axioms(result.stdout, "AxiomaticGW.GKM.PlanePrimitiveCalibration." + name)
        args.output.write_text(source)
    print("Verified the complete plane energy-three frame from the native two-point, cubic and elliptic data.")


if __name__ == "__main__":
    main()
