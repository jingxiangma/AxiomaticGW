#!/usr/bin/env python3
"""Exchange supplied GKM calibrations over the finite-energy Novikov ring.

Keep the complete curve vector in each metric, R and flat-unit coefficient.
The separate calibration file is both a source of finite tables and an
independent commitment to the target's checked projector and curve frames.
"""
import argparse
from itertools import product
import json
from pathlib import Path
import sys
import tempfile

import check_gkm_inputs as codec
import gkm_semisimple_action as jet

KIND = "gkm_localization.novikov_action_jet"
GENERATORS = {"X0": ["H"], "X1": ["E", "F"], "X2": ["E1", "E2", "L"]}
AUDITED = ("bounded_frame", "row_frame", "state_frame", "constant_metric", "certified", "quotient_laws",
           "constant_restrictions", "frameCertified", "classExpression", "classExpression_independent",
           "surfaceClassExpression", "stableDescendant", "source_binding", "unitTranslation",
           "surfaceFormalBoundaryCoefficient", "surfaceHandleRealization", "surfaceSeparatingRealization",
           "surfaceSmoothBoundaryCoefficient", "surfaceHandleDiscrepancy", "surfaceSeparatingDiscrepancy",
           "surfaceSmoothHandle", "surfaceSmoothSeparating")
SURFACES = {"X0": ".plane", "X1": ".hirzebruchOne", "X2": ".blowupTwo"}

# Methods exposed for positive-order inputs with internal edges. Geometric methods
# bind the researcher's cohomology model in the certificate.
SEPARATING_OPERATIONS = (
    ("surface_boundary_uncrossed", "surfaceBoundaryUncrossed", False,
     "The retained curve coefficient after removing incompatible separating inputs."),
    ("surface_boundary_marked_self", "surfaceBoundaryMarkedSelf", False,
     "The two signed flag terms from a marked self-boundary and the remaining inputs."),
    ("surface_separating_erase_crossed", "surfaceSeparatingEraseCrossed", True,
     "Geometric discrepancy after removing a crossed decorated rational tail."),
    ("surface_separating_residual", "surfaceSeparatingResidual", True,
     "Geometric discrepancy on the remaining nodal inputs after the rational comparisons."),
    ("surface_separating_of_rational_cover", "surfaceSeparatingOfRationalCover", True,
     "Equality of the full boundary classes under finite coverage of the supported nodal inputs."),
)


WINDOW_AUDITS = ("surfacePacketMetric", "surfacePacketUnit", "surfaceWindow")
WINDOW = """/-- The submitted surface metric is the accepted Euler pairing. -/
theorem surfacePacketMetric : eta =
    (LinearMap.BilinForm.toMatrix (Pi.basisFun Coefficient (Fin SIZE))
      (EquivariantCalibrationReplay.accepted X).flatPairing.form).map (NovikovSeries.C D) := by
  apply SurfaceQuadratic.constant_metric X frameCertified
  · intro i
    rw [← show euler = (EquivariantCalibrationReplay.request X).euler from state_frame]
    exact (constant_metric i).1
  · exact constant_restrictions
  · exact fun i j β hb ↦ if_neg hb

/-- The submitted unit is the curve-constant unit of the accepted basis. -/
theorem surfacePacketUnit : unit = fun i ↦ NovikovSeries.C D
    ((Pi.single (EquivariantCalibrationReplay.request X).unitIndex 1 : Fin SIZE → Coefficient) i) := by
  funext i β
  by_cases hb : β = 0
  · subst β
    rw [NovikovSeries.coeff_C_zero, Pi.single_apply]
    change (if (0 : X.Curve) = 0 ∧ i = 0 then (1 : Coefficient) else 0) =
      if i = 0 then 1 else 0
    simp only [true_and]
  · rw [unit, if_neg (fun h ↦ hb h.1)]
    exact (NovikovSeries.coeff_C_ne D hb _).symm

/-- Coefficientwise CohFT laws through dimension two under explicit curve geometry. -/
theorem surfaceWindow {C : StableCurveCohomology Coefficient}
    {Z : ∀ l V, [Fintype V] → StrataRealization C l V}
    (G : GiventalSmallSplits.Geometry Z) (H : PrimitiveNovikovWindow.UnitGeometry G)
    (K : PrimitiveNovikovWindow.HandleGeometry G) :
    CurveClassWindow.Laws (D := D) (E := ENERGY) (C := C) 2
      (EquivariantCalibrationReplay.accepted X).flatPairing
      (Pi.single (EquivariantCalibrationReplay.request X).unitIndex 1)
      (fun l S _ _ β hb ↦ frameCertified.flatTensor certified β hb l (Z l S)) :=
  SurfaceQuadratic.packet_laws X frameCertified certified surfacePacketMetric surfacePacketUnit
    (by decide) G H K
"""


GENUS_TWO_AUDITS = {"cubic_inputs": "cubicInputs", "surface_genus_two": "surfaceGenusTwo",
                    "genus_two_sewing": "surfaceGenusTwoSewing"}
GENUS_TWO = """/-- At each supplied curve, the cubic loop and quartic translation used by the
action agree with the independently held calibration. -/
theorem cubicInputs (r : Fin COUNT) :
    (∀ i j, R 3 i j (held_classes r) = held_matrixTable 3 r i j) ∧
    (∀ i, T 4 i (held_classes r) = held_vectorTable 4 r i) := by
  obtain ⟨hc, _, _, _, _, hR, hT⟩ := source_binding
  have hm : matrixTable 3 = held_matrixTable 3 := hR ⟨3, by decide⟩
  have hv : vectorTable 4 = held_vectorTable 4 := hT ⟨4, by decide⟩
  have hr : which (held_classes r) = some r := by
    rw [← hc, row_frame]
    fin_cases r
    all_goals decide +kernel
  constructor <;> intros <;> simp only [R, T, select, hr, hm, hv]

/-- The full unmarked genus-two tensor at every retained curve is unchanged by
restricting the submitted jet to order three. -/
theorem surfaceGenusTwo {C : StableCurveCohomology Coefficient}
    (β : X.Curve) (hb : β ∈ D.bounded ENERGY) (Z : StrataRealization C 2 (Fin 0)) :
    frameCertified.flatTensor certified β hb 2 Z =
      frameCertified.flatTensor (certified.restrictEnergy le_rfl (by decide : 3 ≤ ORDER)) β hb 2 Z := by
  suffices ∀ n (jet : GiventalNovikovJet.Certified D ENERGY n norm inverseNorm R T) (hn : 3 ≤ n),
      frameCertified.flatTensor jet β hb 2 Z =
        frameCertified.flatTensor (jet.restrictEnergy le_rfl hn) β hb 2 Z from
    this ORDER certified (by decide)
  intro n jet hn
  ext a
  rw [frameCertified.flatTensor_apply, frameCertified.flatTensor_apply]
  have hd : StableArity.dimension 2 (Fin 0) ≤ 3 := by decide
  exact GiventalNovikovRestriction.surfaceClass_independent le_rfl frameCertified frameCertified
    jet (jet.restrictEnergy le_rfl hn) β hb
    (by unfold StableArity; decide) (hd.trans hn) hd
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
    (by intros; rfl) _ _ _ (by intros; rfl)

/-- Both ordered gluing laws for the actual submitted genus-two tensor.
The stable-curve operations and geometric relations are explicit inputs. -/
theorem surfaceGenusTwoSewing {C : StableCurveCohomology Coefficient}
    {Z : ∀ l V, [Fintype V] → StrataRealization C l V}
    (G : GiventalSmallSplits.Geometry Z) (H : PrimitiveNovikovWindow.UnitGeometry G)
    (J : PrimitiveNovikovWindow.GenusTwoGeometry G) :
    CurveClassWindow.GenusTwoSewing (D := D) (E := ENERGY) (C := C)
      (EquivariantCalibrationReplay.accepted X).flatPairing
      (fun l V _ _ β hb ↦ frameCertified.flatTensor certified β hb l (Z l V)) :=
  frameCertified.flatTensor_genusTwoSewing certified
    (EquivariantCalibrationReplay.accepted X).flatPairing surfacePacketMetric (by decide) G H J
"""


def audited_theorems(order):
    """Expose edges, dimension-two laws and unmarked genus two at their respective orders."""
    if order == 0:
        return AUDITED
    edges = ("surfaceFourPointUnit", "surfaceTwoPointEllipticSewing",
             "surfaceRationalTailSelf", "surfaceRationalTailHandle") + tuple(
        name for _, name, _, _ in SEPARATING_OPERATIONS)
    return (AUDITED + edges + (WINDOW_AUDITS if order >= 2 else ())
            + (tuple(GENUS_TWO_AUDITS.values()) if order >= 3 else ()))


def request(target, order, energy):
    codec.require(codec.integer(order) >= 0 and codec.integer(energy) >= 0, "Invalid truncation bounds")
    frame, source = jet.frame_request(target)
    weights = frame["energy_weights"]
    codec.require(all(codec.integer(w) > 0 for w in weights), "Nonpositive curve energy")
    classes = [beta for beta in product(*(range(energy // w + 1) for w in weights))
               if sum(w * x for w, x in zip(weights, beta)) <= energy]
    classes.sort(key=lambda b: (sum(w*x for w, x in zip(weights, b)), b))
    return {"target": target, "state_rank": len(frame["points"]), "curve_generators": GENERATORS[target],
            "energy_weights": weights, "energy_bound": energy, "order": order, "points": frame["points"],
            "euler": frame["euler"], "surface_basis": frame["basis"], "source": source, "classes": list(map(list, classes))}


def splits(beta):
    """Enumerate every ordered pair of nonnegative coordinate vectors summing to beta."""
    for left in product(*(range(k+1) for k in beta)):
        yield left, tuple(b-a for a, b in zip(left, beta))


def same(lhs, rhs):
    return json.dumps(lhs, sort_keys=True, separators=(",", ":")) == json.dumps(rhs, sort_keys=True, separators=(",", ":"))


def packet(target, order, energy, calibration):
    req = request(target, order, energy)
    raw = jet.decode(calibration)
    codec.require(isinstance(raw, dict) and set(raw) in ({"request", "rows"}, {"request", "rows", "provenance"}), "Malformed calibration source")
    codec.require(same(raw["request"], req), "External source is bound to a different curve or projector frame")
    return {"schema_version": 2, "kind": KIND, "proof_status": "candidate_data", "request": req,
            "conventions": {**jet.CONVENTIONS, "metric": "diagonal_novikov_norms",
                            "curve_product": "ordered_full_coordinate_convolution"},
            "calibration_source": {"kind": "external_novikov_calibration", "sha256": jet.sha(calibration),
                                   **({"declared_provenance": raw["provenance"]} if "provenance" in raw else {})},
            "rows": raw["rows"]}


def read_rows(rows, req):
    size, order = req["state_rank"], req["order"]
    codec.require(isinstance(rows, list) and len(rows) == len(req["classes"]), "Incomplete bounded curve frame")
    result = {}
    for row, beta in zip(rows, req["classes"]):
        codec.require(isinstance(row, dict) and set(row) == {"class", "metric", "inverse_metric", "r_matrix", "translation",
                                                             "surface_to_projector", "projector_to_surface"}
                      and same(row["class"], beta), "Curve rows must follow the complete ordered effective frame")
        for key in ("metric", "inverse_metric"):
            codec.require(isinstance(row[key], list) and len(row[key]) == size, "Wrong diagonal metric shape")
        g = [jet.RF.from_json(v) for v in row["metric"]]
        h = [jet.RF.from_json(v) for v in row["inverse_metric"]]
        r, t = jet.read_jet(row, size, order)
        result[tuple(beta)] = (g, h, r, t, codec.matrix(row["surface_to_projector"], size),
                               codec.matrix(row["projector_to_surface"], size))
    return result


def check(raw, target, order, energy, calibration):
    expected = packet(target, order, energy, calibration)
    report = jet.decode(raw)
    codec.require(isinstance(report, dict) and set(report) == set(expected), "Malformed Novikov jet")
    for key in expected.keys() - {"rows"}:
        codec.require(same(report[key], expected[key]), "Changed Novikov request, convention or provenance: " + key)
    req = expected["request"]
    rows = read_rows(report["rows"], req)
    zero = (0,)*len(req["energy_weights"])
    size = req["state_rank"]
    g0, h0, _, _, p0, q0 = rows[zero]
    state, _ = jet.frame_request(target)
    eta0 = codec.matrix(state["metric"], size)
    codec.require(p0 == codec.matrix(state["basis_to_fixedpoint"], size) and
                  q0 == codec.matrix(state["fixedpoint_to_basis"], size), "Constant basis differs from state bundle")
    for v, g, h in zip(req["euler"], g0, h0):
        e = jet.RF.from_json(v)
        codec.require(e != 0 and h == e and g * e == 1, "Constant metric differs from fixed Euler frame")
    for beta, (g, h, r, t, p, q) in rows.items():
        pairs = list(splits(beta))
        for i in range(size):
            gh = sum(rows[a][0][i] * rows[b][1][i] for a, b in pairs)
            codec.require(gh == int(beta == zero), f"Inverse metric fails at {beta}, projector {i}")
            for j in range(size):
                codec.require(r[0][i][j] == int(beta == zero and i == j), "Changed constant loop coefficient")
        # Take the product of R(-z)^t, the moving diagonal metric, and R(z).
        triples = [(a, b, c) for ab, c in pairs for a, b in splits(ab)]
        for i in range(size):
            codec.require(p[i][0] == int(beta == zero), "Surface unit is not the projector unit")
            for j in range(size):
                ident = int(beta == zero and i == j)
                for left, right in ((4, 5), (5, 4)):
                    pair = sum(rows[a][left][i][k] * rows[b][right][k][j] for a, b in pairs
                               for k in range(size) if rows[a][left][i][k] != 0 and rows[b][right][k][j] != 0)
                    codec.require(pair == ident, f"Moving basis inverse fails at {beta}, entry ({i},{j})")
                metric = sum(rows[a][4][k][i] * rows[b][0][k] * rows[c][4][k][j]
                             for a,b,c in triples for k in range(size)
                             if rows[a][4][k][i] != 0 and rows[b][0][k] != 0 and rows[c][4][k][j] != 0)
                codec.require(metric == (eta0[i][j] if beta == zero else 0),
                              f"Moving basis fails to recover the surface metric at {beta}, entry ({i},{j})")
        for n in range(order+1):
            for i in range(size):
                for j in range(size):
                    gram = sum((-1)**u * rows[a][2][u][k][i] * rows[b][0][k] * rows[c][2][n-u][k][j]
                               for a, b, c in triples for u in range(n+1) for k in range(size)
                               if rows[a][2][u][k][i] != 0 and rows[b][0][k] != 0 and rows[c][2][n-u][k][j] != 0)
                    codec.require(gram == (g[i] if n == 0 and i == j else 0),
                                  f"Symplectic coefficient fails at {beta}, order {n}, entry ({i},{j})")
        for n in range(order+2):
            for i in range(size):
                translated = sum(rows[a][2][u][i][j] * rows[b][3][n-u][j]
                                 for a, b in pairs for u in range(min(n, order)+1) for j in range(size)
                                 if rows[a][2][u][i][j] != 0 and rows[b][3][n-u][j] != 0)
                rhs = sum(r[n-1][i]) + (-int(n == 1 and beta == zero)) if n else 0
                codec.require(translated == rhs, f"Flat-unit coefficient fails at {beta}, order {n}, projector {i}")
    codec.require(rows == read_rows(expected["rows"], req), "Coefficients differ from independently held calibration")
    return report


def lean_source(report, calibration, *, certification=None, arithmetic=None):
    """Emit the action, optionally deriving its jet and frame from native coefficient theorems.

    The optional Lean declarations are supplied by a proof generator for a known
    target, either as text or as a function of the denominator names.
    An arithmetic generator can supply factored denominator proofs
    and the local arithmetic tactic for a known frame. The public packet
    command always checks arbitrary inputs directly.
    """
    req, rows = report["request"], report["rows"]
    held = jet.decode(calibration)["rows"]
    name = next(n for t, n, _ in jet.FRAMES if t == req["target"])
    surface = SURFACES[req["target"]]
    size, count = req["state_rank"], len(rows)
    energy, order = req["energy_bound"], req["order"]
    prefix = "AxiomaticGW.GKM.ImportedNovikovJet_" + jet.sha(json.dumps(report, sort_keys=True).encode())[:16]
    state, _ = jet.frame_request(req["target"])
    values = list(req["euler"]) + [v for line in state["metric"] for v in line]
    for row in rows + held:
        values += row["metric"] + row["inverse_metric"]
        values.extend(v for key in ("surface_to_projector", "projector_to_surface") for line in row[key] for v in line)
        values.extend(v for mat in row["r_matrix"] for line in mat for v in line)
        values.extend(v for line in row["translation"] for v in line)
    coeffs, scalar, factors = jet.coefficient_source(values, [v["numerator"] for v in req["euler"]])
    lines = ["import AxiomaticGW.GKM.GiventalUnitTranslation", "import AxiomaticGW.GKM.SurfacePacketUnit",
             "import AxiomaticGW.GKM.GiventalEllipticTwoGeometricSewing", "import AxiomaticGW.GKM.SurfacePacketSmoothPullback",
             "import AxiomaticGW.GKM.PacketDescendant", "import AxiomaticGW.GKM.Fixtures.SurfaceFrames",
             "import AxiomaticGW.Surfaces.CurveClasses", "import Mathlib.Algebra.CharP.Algebra",
             "import Mathlib.RingTheory.MvPolynomial.Basic", "import Mathlib.Tactic.FinCases",
             "import Mathlib.Tactic.FieldSimp", "import Mathlib.Tactic.NormNum", "import Mathlib.Tactic.Ring",
             "", f"namespace {prefix}", "open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients Matrix",
             "noncomputable section", "set_option maxHeartbeats 0", f"abbrev X := SurfaceTarget{surface}",
             "abbrev D := X.effective", "abbrev Series := NovikovSeries D Coefficient", ""] + coeffs
    if order >= 1:
        lines[:0] = ["import AxiomaticGW.GKM.SurfacePacketSeparatingEdges",
                     "import AxiomaticGW.GKM.SurfacePacketCrossedComparison",
                     "import AxiomaticGW.GKM.SurfacePacketRationalComparison"]
    v = jet.vector
    indices = {tuple(b): i for i, b in enumerate(req["classes"])}
    for beta, i in indices.items():
        lines += [f"def b{i} : X.Curve := " + ("0" if i == 0 else v(list(map(str, beta))))]
    frame = "{" + ", ".join(f"b{i}" for i in range(count)) + "}"
    lines += ["", f"theorem bounded_frame : D.bounded {energy} = {frame} := by",
              "  rw [← X.bounded_eq]; decide +kernel", ""]
    # Discharge finite-set membership and the ordered split lists once per class
    # independently of any matrix values or proposed identities.
    for beta, i in indices.items():
        pairs = [f"(b{indices[a]}, b{indices[b]})" for a, b in splits(beta)]
        dec = "{" + ", ".join(pairs) + "}"
        lines += [f"private theorem splits{i} (f : X.Curve × X.Curve → Coefficient) :",
                  f"    (∑ u ∈ D.splittings b{i}, f u) = " + " + ".join("f " + pair for pair in pairs) + " := by",
                  f"  have h : D.splittings b{i} = {dec} := by rw [← X.splittings_eq]; decide +kernel",
                  "  rw [h]", ("  simp only [Finset.sum_singleton]" if len(pairs) == 1 else
                                "  simp +decide [Finset.sum_insert" + (", add_assoc" if len(pairs) > 2 else "") + "]"), ""]
    lines += [f"private def which (b : X.Curve) : Option (Fin {count}) :="]
    lines += [f"  if b = b{i} then some {i} else" for i in range(count)]
    lines += ["  none", "", f"private def select (f : Fin {count} → Coefficient) (b : X.Curve) : Coefficient :=",
              "  match which b with | some u => f u | none => 0", ""]
    for i in range(count):
        lines += [f"private theorem which{i} : which b{i} = some {i} := by decide +kernel"]
        if i > 0:
            lines += [f"private theorem nz{i} : b{i} ≠ 0 := by decide +kernel"]
    lines += ["", f"def euler : Fin {size} → Coefficient := " + v([scalar(x) for x in req["euler"]])]
    def tables(data, prefix):
        result = [f"def {prefix}classes : Fin {count} → X.Curve := " +
                  v([v([str(c) for c in row["class"]]) for row in data])]
        for ident, key in (("normTable", "metric"), ("inverseNormTable", "inverse_metric")):
            table = v([v(list(map(scalar, row[key]))) for row in data])
            result += [f"def {prefix}{ident} : Fin {count} → Fin {size} → Coefficient := {table}"]
        for ident, key in (("forwardTable", "surface_to_projector"), ("backwardTable", "projector_to_surface")):
            table = v([v([v(list(map(scalar, line))) for line in row[key]]) for row in data])
            result += [f"def {prefix}{ident} : Fin {count} → Matrix (Fin {size}) (Fin {size}) Coefficient := {table}"]
        result += [f"def {prefix}matrixTable : ℕ → Fin {count} → Matrix (Fin {size}) (Fin {size}) Coefficient"]
        for k in range(order+1):
            result += [f"  | {k} => " + v([v([v(list(map(scalar, line))) for line in row["r_matrix"][k]]) for row in data])]
        result += ["  | _ => 0", f"def {prefix}vectorTable : ℕ → Fin {count} → Fin {size} → Coefficient"]
        for k in range(order+2):
            result += [f"  | {k} => " + v([v(list(map(scalar, row["translation"][k]))) for row in data])]
        return result + ["  | _ => 0", ""]

    lines += tables(rows, "") + tables(held, "held_")
    lines += [f"theorem row_frame : classes = {v([f'b{i}' for i in range(count)])} := by decide +kernel", ""]
    lines += [f"def P : Matrix (Fin {size}) (Fin {size}) Series := fun i j b ↦ select (fun u ↦ forwardTable u i j) b",
              f"def Q : Matrix (Fin {size}) (Fin {size}) Series := fun i j b ↦ select (fun u ↦ backwardTable u i j) b",
              f"private def flatMetric : Matrix (Fin {size}) (Fin {size}) Coefficient := " +
              v([v(list(map(scalar, line))) for line in state["metric"]]),
              f"def eta : Matrix (Fin {size}) (Fin {size}) Series := fun i j b ↦ if b = 0 then flatMetric i j else 0",
              f"def unit : Fin {size} → Series := fun i b ↦ if b = 0 ∧ i = 0 then 1 else 0",
              f"def norm (i : Fin {size}) : Series := fun b ↦ select (fun u ↦ normTable u i) b",
              f"def inverseNorm (i : Fin {size}) : Series := fun b ↦ select (fun u ↦ inverseNormTable u i) b",
              f"def R (k : ℕ) : Matrix (Fin {size}) (Fin {size}) Series :=",
              "  fun i j b ↦ select (fun u ↦ matrixTable k u i j) b",
              f"def T (k : ℕ) (i : Fin {size}) : Series := fun b ↦ select (fun u ↦ vectorTable k u i) b", ""]
    which = [f"which{i}" for i in range(count)]
    nonzero = [n+"_ne" for n in factors.values()]
    simps = ["GiventalNovikovFrame.mulCoeff", "GiventalNovikovFrame.metricCoeff",
             "P", "Q", "forwardTable", "backwardTable", "held_forwardTable", "held_backwardTable",
             "eta", "flatMetric", "unit", "GiventalNovikovJet.gramCoeff", "GiventalNovikovJet.translationCoeff",
             "GiventalNovikovJet.translationRhs", "GiventalNovikovJet.productCoeff"] + [f"splits{i}" for i in range(count)]
    simps += ["norm", "inverseNorm", "normTable", "inverseNormTable", "R", "T", "euler",
              "matrixTable", "vectorTable", "held_normTable", "held_inverseNormTable", "held_matrixTable",
              "held_vectorTable", "select", *which, *[f"nz{i}" for i in range(1,count)],
              "Finset.sum_range_succ", "Fin.sum_univ_succ", "Matrix.cons_val_two", "Matrix.cons_val_three",
              "Matrix.cons_val_four"]
    membership = "Finset.mem_insert, Finset.mem_singleton" if count > 1 else "Finset.mem_singleton"
    cases = (f"rw [bounded_frame] at hb; simp only [{membership}] at hb; " +
             "rcases hb with " + " | ".join(["rfl"]*count) + (" <;>" if count > 1 else ";"))
    loop_cases = f"{cases} fin_cases k <;>" if order else f"fin_cases k; {cases}"
    if arithmetic is None:
        lines += ['local macro "novikov_arithmetic" : tactic => `(tactic|',
                  "  (norm_num [" + ", ".join(simps + nonzero) + "] <;>",
                  "    (try norm_num [b0]) <;> (try field_simp [" + ", ".join(nonzero) + "]) <;> (try ring_nf) <;>",
                  "    (try simp only [" + ", ".join(factors.values()) + "]) <;> (try field_simp) <;> ring))", ""]
    else:
        lines += arithmetic("\n".join(lines), simps)
    lines += [
              f"theorem state_frame : euler = SurfaceFrames.{name}.request.euler := by",
              f"  funext i; fin_cases i <;> simp only [SurfaceFrames.{name}.request] <;> novikov_arithmetic",
              "", f"theorem constant_metric (i : Fin {size}) : norm i b0 = (euler i)⁻¹ ∧ inverseNorm i b0 = euler i := by",
              "  fin_cases i <;> constructor <;> novikov_arithmetic", ""]
    if certification is None:
        lines += [f"theorem certified : GiventalNovikovJet.Certified D {energy} {order} norm inverseNorm R T where",
                  f"  inverseMetric := by intro b hb i; {cases} fin_cases i <;> novikov_arithmetic",
                  f"  normalized := by intro b hb i j; {cases} fin_cases i <;> fin_cases j <;> novikov_arithmetic",
                  f"  symplectic := by intro k b hb i j; {loop_cases} fin_cases i <;> fin_cases j <;> novikov_arithmetic",
                  f"  flatUnit := by intro k b hb i; {cases} fin_cases k <;> fin_cases i <;> novikov_arithmetic", ""]
    lines += [f"theorem constant_restrictions (i j : Fin {size}) : P i j b0 = SurfaceFrames.{name}.request.restrictions i j := by",
              f"  fin_cases i <;> fin_cases j <;> simp only [SurfaceFrames.{name}.request] <;> novikov_arithmetic", ""]
    if certification is None:
        lines += [f"theorem frameCertified : GiventalNovikovFrame.Certified D {energy} norm P Q eta unit where",
                  f"  forwardInverse := by intro b hb i j; {cases} fin_cases i <;> fin_cases j <;> novikov_arithmetic",
                  f"  inverseForward := by intro b hb i j; {cases} fin_cases i <;> fin_cases j <;> novikov_arithmetic",
                  f"  unit := by intro b hb i; {cases} fin_cases i <;> novikov_arithmetic",
                  f"  metric := by intro b hb i j; {cases} fin_cases i <;> fin_cases j <;> novikov_arithmetic", ""]
    else:
        proof = certification(factors) if callable(certification) else certification
        lines += [proof, ""]
    lines += ["section", "variable {C : StableCurveCohomology Coefficient} {S : Type} [Fintype S]", "",
              f"def classExpression (b : X.Curve) (hb : b ∈ D.bounded {energy}) (genus : ℕ) (_s : StableArity genus S)",
              f"    (_d : StableArity.dimension genus S ≤ {order}) (Z : StrataRealization C genus S)",
              f"    (a : S → Fin {size} → Series) : C.H genus S := GiventalNovikovGraphAction.graphClass certified b hb genus Z a", "",
              f"def surfaceClassExpression (b : X.Curve) (hb : b ∈ D.bounded {energy}) (genus : ℕ) (_s : StableArity genus S)",
              f"    (_d : StableArity.dimension genus S ≤ {order}) (Z : StrataRealization C genus S)",
              f"    (a : S → Fin {size} → Series) : C.H genus S := frameCertified.surfaceClass certified b hb genus Z a",
              f"def stableDescendant [DecidableEq S] {{genus : ℕ}} (st : StableArity genus S)",
              "    (Z : StrataRealization C genus S) (psi : PsiClasses C) (integration : StableCurveIntegration C)",
              f"    (cal : ℕ → X.Curve → (Fin {size} → Coefficient) →ₗ[Coefficient] (Fin {size} → Coefficient))",
              f"    (hd : StableArity.dimension genus S ≤ {order}) (b : X.Curve) (hb : b ∈ D.bounded {energy})",
              f"    (powers : S → ℕ) (insertions : S → Fin {size} → Coefficient) : Coefficient :=",
              "  PacketDescendant.descendant frameCertified certified st Z psi integration cal hd b hb powers insertions", "",
              f"theorem classExpression_independent {{M genus : ℕ}} {{g' h' : Fin {size} → Series}}",
              f"    {{R' : ℕ → Matrix (Fin {size}) (Fin {size}) Series}} {{T' : ℕ → Fin {size} → Series}}",
              f"    (other : GiventalNovikovJet.Certified D {energy} M g' h' R' T')",
              f"    (b : X.Curve) (hb : b ∈ D.bounded {energy}) (st : StableArity genus S)",
              f"    (hn : StableArity.dimension genus S ≤ {order}) (hm : StableArity.dimension genus S ≤ M)",
              f"    (hg : ∀ i c, c ∈ D.bounded {energy} → norm i c = g' i c)",
              f"    (hh : ∀ i c, c ∈ D.bounded {energy} → inverseNorm i c = h' i c)",
              f"    (hr : ∀ k ≤ StableArity.dimension genus S, ∀ i j c, c ∈ D.bounded {energy} → R k i j c = R' k i j c)",
              f"    (ht : ∀ k ≤ StableArity.dimension genus S + 1, ∀ i c, c ∈ D.bounded {energy} → T k i c = T' k i c)",
              f"    (Z : StrataRealization C genus S) (a : S → Fin {size} → Series) :",
              "    classExpression b hb genus st hn Z a = GiventalNovikovGraphAction.graphClass other b hb genus Z a :=",
              "  GiventalNovikovGraphAction.graphClass_independent certified other b hb st hn hm hg hh hr ht Z a",
              "end", "", "theorem quotient_laws : type_of% certified.quotient_laws := certified.quotient_laws", "",
              "/-- The ordered indices and every retained scalar match the separately supplied source file. -/",
              "theorem source_binding : classes = held_classes ∧ normTable = held_normTable ∧",
              "    inverseNormTable = held_inverseNormTable ∧ forwardTable = held_forwardTable ∧ backwardTable = held_backwardTable ∧",
              f"    (∀ k : Fin {order+1}, matrixTable k = held_matrixTable k) ∧",
              f"    (∀ k : Fin {order+2}, vectorTable k = held_vectorTable k) := by",
              "  refine ⟨by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_⟩"]
    for key, matrix, indexed in (("metric",False,False), ("inverse_metric",False,False),
                                 ("surface_to_projector",True,False), ("projector_to_surface",True,False),
                                 ("r_matrix",True,True), ("translation",False,True)):
        intro = "intro k; " if indexed else ""
        if same([row[key] for row in rows], [row[key] for row in held]):
            lines.append("  · " + intro + "rfl")
        else:
            binders = "u i j" if matrix else "u i"
            indices_to_split = (["k"] if indexed else []) + binders.split()
            proof = " <;> ".join([f"fin_cases {i}" for i in indices_to_split] + ["novikov_arithmetic"])
            lines.append(f"  · {intro}funext {binders}; {proof}")
    lines += ["", "/-- The actual translation agrees with the inverse loop on the submitted window. -/",
              f"theorem unitTranslation (p : ℕ) (hp : p ≤ {order}) (i : Fin {size}) :",
              f"    GiventalNovikovEdge.project D {energy} (T (p + 1) i) +",
              "      (GiventalNovikovGraphAction.factors certified).leg p i 1 = if p = 0 then 1 else 0 :=",
              "  GiventalUnitTranslation.unit_leg certified p hp i", ""]
    formal = "frameCertified.surface_formalBoundary_coefficient certified b hb"
    lines += ["/-- Curve coefficient of an ordered marked graph in this formal boundary expansion. -/",
              f"theorem surfaceFormalBoundaryCoefficient (b : X.Curve) (hb : b ∈ D.bounded {energy}) :",
              f"    type_of% ({formal}) :=", f"  {formal}", ""]
    term = "frameCertified.surface_smooth_boundary_coefficient (S := S) (g := g) certified b hb"
    lines += ["/-- Exact coefficient of a specified decoration contributed by one smooth vertex. -/",
              f"theorem surfaceSmoothBoundaryCoefficient (b : X.Curve) (hb : b ∈ D.bounded {energy})",
              f"    (S : Type) [Fintype S] (g : ℕ) : type_of% ({term}) :=", f"  {term}", ""]
    for name, method in (("surfaceHandleRealization", "surface_handle_realization"),
                         ("surfaceSeparatingRealization", "surface_separating_realization"),
                         ("surfaceHandleDiscrepancy", "surface_handle_discrepancy"),
                         ("surfaceSeparatingDiscrepancy", "surface_separating_discrepancy")):
        handle = name.startswith("surfaceHandle")
        genus_argument = " (g := g)" if handle else ""
        genus_binder = " (g : ℕ)" if handle else ""
        realized = f"frameCertified.{method} (C := C) (S := S){genus_argument} certified b hb"
        lines += [f"/-- The submitted frame and calibration specialize `{method}` on this curve window. -/",
                  f"theorem {name} (C : StableCurveCohomology Coefficient) (b : X.Curve)",
                  f"    (hb : b ∈ D.bounded {energy}) (S : Type) [Fintype S]{genus_binder} :",
                  f"    type_of% ({realized}) :=", f"  {realized}", ""]
    for name, method, extra_parameters, extra_arguments in (
        ("surfaceSmoothHandle", "surface_smooth_handle", "", ""),
        ("surfaceSmoothSeparating", "surface_smooth_separating", " (h : ℕ) (V : Type) [Fintype V]",
         " (h := h) (V := V)"),
    ):
        proof = f"frameCertified.{method} (C := C) (g := g) (S := S){extra_arguments} certified b hb"
        lines += ["/-- Geometric restriction of a smooth graph contribution with all other inputs retained. -/",
                  f"theorem {name} (C : StableCurveCohomology Coefficient) (b : X.Curve)",
                  f"    (hb : b ∈ D.bounded {energy}) (g : ℕ) (S : Type) [Fintype S]{extra_parameters} :",
                  f"    type_of% ({proof}) :=", f"  {proof}", ""]
    if order >= 1:
        # Specialize to the submitted frame and curve; leave the geometric realization
        # visible in the theorem's inferred type as in the library entry point.
        proof = ("frameCertified.surface_fourPoint_unit_of_geometry (C := C) certified "
                 f"b hb (by decide : 1 ≤ {order})")
        lines += ["/-- Forgetting this packet's surface unit pulls back its three-point class. -/",
                  "theorem surfaceFourPointUnit (C : StableCurveCohomology Coefficient) (b : X.Curve)",
                  f"    (hb : b ∈ D.bounded {energy}) : type_of% ({proof}) :=",
                  f"  {proof}", ""]
        sewing = ("frameCertified.surface_twoPointElliptic_sewing_of_geometry (C := C) certified "
                  f"b hb (by decide : 1 ≤ {order})")
        lines += ["/-- Restriction of the two-marked elliptic class in this packet's surface basis. -/",
                  "theorem surfaceTwoPointEllipticSewing (C : StableCurveCohomology Coefficient) (b : X.Curve)",
                  f"    (hb : b ∈ D.bounded {energy}) : type_of% ({sewing}) :=",
                  f"  {sewing}", ""]
        for name, library_theorem, description in (
            ("surfaceRationalTailSelf", "surface_rationalTail_self",
             "Self-intersection of a supported decorated tail term in this surface packet."),
            ("surfaceRationalTailHandle", "surface_rationalTail_handle",
             "Nonseparating restriction of a supported decorated tail term in this surface packet."),
        ):
            proof = f"frameCertified.{library_theorem} (C := C) certified b hb"
            lines += [f"/-- {description} -/",
                      f"theorem {name} (C : StableCurveCohomology Coefficient) (b : X.Curve)",
                      f"    (hb : b ∈ D.bounded {energy}) : type_of% ({proof}) :=",
                      f"  {proof}", ""]
        for method, name, geometric, description in SEPARATING_OPERATIONS:
            model = " (C : StableCurveCohomology Coefficient)" if geometric else ""
            argument = " (C := C)" if geometric else ""
            proof = f"frameCertified.{method}{argument} (S := S) certified b hb"
            lines += [f"/-- {description} -/", f"theorem {name}{model} (b : X.Curve)",
                      f"    (hb : b ∈ D.bounded {energy}) (S : Type) [Fintype S] :",
                      f"    type_of% ({proof}) :=", f"  {proof}", ""]
    if order >= 2:
        lines.insert(0, "import AxiomaticGW.GKM.Fixtures.SurfacePacketWindow")
        lines.append(WINDOW.replace("SIZE", str(size)).replace("ENERGY", str(energy)))
    if order >= 3:
        lines.insert(0, "import AxiomaticGW.GKM.Fixtures.SurfaceGenusTwoPacket")
        lines.append(GENUS_TWO.replace("COUNT", str(count)).replace("ENERGY", str(energy))
                     .replace("ORDER", str(order)))
    for theorem in audited_theorems(order):
        lines.append(f"#print axioms {prefix}.{theorem}")
    return "\n".join(lines + ["end", f"end {prefix}", ""]), prefix


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for command in ("request", "export", "check", "replay"):
        sub = commands.add_parser(command)
        sub.add_argument("--target", choices=GENERATORS, required=True)
        sub.add_argument("--order", required=True, type=int)
        sub.add_argument("--energy", required=True, type=int)
        if command != "request":
            sub.add_argument("--calibration", type=Path, required=True)
        if command in ("replay", "check"):
            sub.add_argument("packet", type=Path)
        if command != "check":
            sub.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    params = args.target, args.order, args.energy
    if args.command == "request":
        args.output.write_text(json.dumps(request(*params), sort_keys=True, indent=2) + "\n")
        return
    calibration = args.calibration.read_bytes()
    if args.command == "export":
        raw = (json.dumps(packet(*params, calibration), sort_keys=True, indent=2)+"\n").encode()
        check(raw, *params, calibration)
        args.output.write_bytes(raw)
        return
    report = check(args.packet.read_bytes(), *params, calibration)
    if args.command == "check":
        print(json.dumps({"checked": "finite_novikov_jet", "classes": report["request"]["classes"]}))
        return
    from gw_query import checked_axioms, replay_lean
    source, prefix = lean_source(report, calibration)
    with tempfile.TemporaryDirectory(prefix="gw-novikov-calibration-") as tmp:
        path = Path(tmp) / "NovikovCalibration.lean"
        path.write_text(source)
        result = replay_lean(path)
        codec.require(result.returncode == 0 and "sorryAx" not in result.stdout,
                      "Lean rejected the finite Novikov action.\n" + result.stdout[:3000])
        for theorem in audited_theorems(args.order):
            checked_axioms(result.stdout, prefix + "." + theorem)
    args.output.write_text(source)
    print(json.dumps({"theorem": prefix+".certified", "bounded_frame": prefix+".bounded_frame",
                      "quotient_laws": prefix+".quotient_laws", "source_binding": prefix+".source_binding",
                      "moving_frame": prefix+".frameCertified", "class_expression": prefix+".classExpression",
                      "surface_class_expression": prefix+".surfaceClassExpression",
                      "stable_descendant": prefix+".stableDescendant", "unit_translation": prefix+".unitTranslation",
                      "surface_smooth_handle": prefix+".surfaceSmoothHandle",
                      "surface_smooth_separating": prefix+".surfaceSmoothSeparating",
                      "surface_smooth_boundary_coefficient": prefix+".surfaceSmoothBoundaryCoefficient",
                      "surface_handle_discrepancy": prefix+".surfaceHandleDiscrepancy",
                      "surface_separating_discrepancy": prefix+".surfaceSeparatingDiscrepancy",
                      "surface_handle_realization": prefix+".surfaceHandleRealization",
                      "surface_separating_realization": prefix+".surfaceSeparatingRealization",
                      "surface_formal_boundary_coefficient": prefix+".surfaceFormalBoundaryCoefficient",
                      **({"surface_window": prefix+".surfaceWindow"} if args.order >= 2 else {}),
                      **({key: f"{prefix}.{name}" for key, name in GENUS_TWO_AUDITS.items()}
                         if args.order >= 3 else {}),
                      **({"surface_four_point_unit": prefix+".surfaceFourPointUnit",
                          "surface_two_point_elliptic_sewing": prefix+".surfaceTwoPointEllipticSewing",
                          "surface_rational_tail_self": prefix+".surfaceRationalTailSelf",
                          "surface_rational_tail_handle": prefix+".surfaceRationalTailHandle",
                          **{method: f"{prefix}.{name}" for method, name, _, _ in SEPARATING_OPERATIONS}}
                         if args.order >= 1 else {})}))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, TypeError) as error:
        print(str(error), file=sys.stderr)
        sys.exit(1)
