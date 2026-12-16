#!/usr/bin/env python3
"""Replay the normalized primitive cubic candidate from the pinned GKM evidence.

Lean checks the literal coefficients through R_3 and T_4 and both moving
frame tables against the constructed first-window jet. The normalized
moving quantum differential equation remains a geometric input.
"""

import argparse
import json
from pathlib import Path
import tempfile

from check_gkm_inputs import require
import gkm_blowup_primitive_binding as binding
import gkm_novikov_action as exchange
from gkm_packet_descendant import verify_stage
import gkm_primitive_cubic as cubic
from gkm_semisimple_action import decode, sha


IMPORTS = """import AxiomaticGW.GKM.Fixtures.PrimitiveCubicWindow
import AxiomaticGW.GKM.Fixtures.PrimitiveCubicComparison
import AxiomaticGW.GKM.Fixtures.PrimitiveCubicResponse
import AxiomaticGW.GKM.Fixtures.PrimitivePacketThreePoint
import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticCoefficients
"""
AUDITS = (*binding.COEFFICIENT_AUDITS, "native_loop_two", "native_loop_three",
          "native_cubic_transport", "native_cubic_connection", "native_cubic_moment",
          "native_genusTwoHodge")


# Use the type of the exact specialization to avoid unfolding the graph sum
# when Lean compares Index X with the packet's concrete Fin rank.
HODGE_PROOF = """PrimitiveNovikovWindow.imported_genusTwoHodge X frameCertified certified member0
    (fun i ↦ native_inverseNorm i 0 member0) (fun k hk i j ↦ native_loop k hk i j 0 member0) B a"""


COMPARISONS = """
/-- The submitted positive cubic entries agree with the normalized
moving-frame candidate in each retained primitive direction. -/
theorem native_cubic_transport (d : Fin (PrimitiveNovikovWindow.count X)) :
    (fun i j ↦ R 3 i j (PrimitiveNovikovWindow.curve X d)) =
      PrimitiveCubicTransport.cubic X (PrimitiveNovikovWindow.direction X d) := by
  rw [← PrimitiveNovikovWindow.cubic_curve]
  funext i j
  exact native_loop 3 (by decide) i j _ (PrimitiveNovikovWindow.curve_mem X d)

/-- Any cubic matrix with the prescribed classical part and an extension
through the next normalized moving-frame equation has the packet entries
in every retained primitive direction. -/
theorem native_cubic_connection (Y W : PrimitiveQuadraticLoop.Mat X)
    (hY : PrimitiveCubicConnection.ClassicalPart X 3 Y)
    (hQ : PrimitiveCubicConnection.Equation X (PrimitiveQuadraticLoop.quadratic X) Y)
    (hW : PrimitiveCubicConnection.Equation X Y W) (d : Fin (PrimitiveNovikovWindow.count X)) :
    (fun i j ↦ R 3 i j (PrimitiveNovikovWindow.curve X d)) =
      PrimitiveCubicConnection.variation X (PrimitiveNovikovWindow.direction X d) Y := by
  rw [native_cubic_transport, PrimitiveCubicConnection.unique X Y hY hQ W hW,
    PrimitiveCubicConnection.cubic_variation]

/-- An independent test for a single retained direction. The marked response
is the residual diagonal part, with the other graph terms removed. -/
theorem native_cubic_moment (ev : StrataModule 2 (Fin 1) →ₗ[ℚ] ℚ)
    (h : ev (RelationCertificate.interpret GenusTwoClassicalCubicRows.columns
      GenusTwoClassicalCubicRows.cubic) = 1 / 24)
    (Y : PrimitiveQuadraticLoop.Mat X)
    (hY : PrimitiveCubicConnection.ClassicalPart X 3 Y)
    (hQ : PrimitiveCubicConnection.Equation X (PrimitiveQuadraticLoop.quadratic X) Y)
    (d : Fin (PrimitiveNovikovWindow.count X)) :
    (fun i j ↦ R 3 i j (PrimitiveNovikovWindow.curve X d)) =
      PrimitiveCubicConnection.variation X (PrimitiveNovikovWindow.direction X d) Y ↔
      ∀ i, PrimitiveCubicResponse.response X ev Y (PrimitiveNovikovWindow.direction X d) i = 0 := by
  rw [native_cubic_transport]
  exact PrimitiveCubicResponse.variation_iff X ev h Y hY hQ _

/-- The zero curve gives the unmarked genus-two Hodge class under the
stable-curve geometric laws, independently of positive-curve transport. -/
theorem native_genusTwoHodge {C : StableCurveCohomology Coefficient}
    {Z : ∀ g V, [Fintype V] → StrataRealization C g V}
    {G : GiventalSmallSplits.Geometry Z} (B : UnmarkedGenusTwo.Geometry G)
    (a : Fin 0 → BlowupQuantumIdempotents.Index X → Coefficient) :
    type_of% (""" + HODGE_PROOF + """) :=
  """ + HODGE_PROOF + """
"""


def cubic_binding(curves, energy, idx, split):
    """Lift the previous orders, then prove the cubic and shifted quartic coefficients."""
    w = "PrimitiveNovikovWindow."
    series = f"D ({w}seriesLoop X) ({w}quadraticSeries X) ({w}cubicSeries X)"
    lines = [f"theorem native_loop_three (i j : {idx}) (b : X.Curve) (hb : b ∈ D.bounded {energy}) :",
             f"    R 3 i j b = {w}cubicSeries X i j b := by", split,
             f"  · rw [show {w}cubicSeries X i j b0 = _ from {w}cubic_zero_explicit X i j]",
             "    simp only [R, select, which0]",
             "    fin_cases i <;> fin_cases j <;> native_arith"]
    for u, curve in enumerate(curves[1:], 1):
        lines += [f"  · have h := {w}cubic_from_lower X ({curve.index(1)} : Fin {len(curves)-1}) i j",
                  f"    rw [← curve{u}, ← native_loop_one i j b{u} member{u},",
                  f"      ← native_loop_two i j b{u} member{u}] at h",
                  f"    rw [h]; simp only [R, select, which{u}]",
                  "    fin_cases i <;> fin_cases j <;> native_arith"]
    lines += [f"theorem native_loop (k : ℕ) (hk : k ≤ 3) (i j : {idx}) (b : X.Curve) (hb : b ∈ D.bounded {energy}) :",
              f"    R k i j b = GiventalNovikovJet.cubicLoop {series} k i j b := by",
              "  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl"]
    for k in range(3):
        lines.append(f"  · exact native_loop_quadratic {k} (by decide) i j b hb")
    lines += ["  · exact native_loop_three i j b hb",
              f"theorem native_translation (k : ℕ) (hk : k ≤ 4) (i : {idx}) (b : X.Curve) (hb : b ∈ D.bounded {energy}) :",
              f"    T k i b = GiventalNovikovJet.cubicTranslation {series} k i b := by",
              "  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl"]
    for k in range(4):
        lines.append(f"  · exact native_translation_quadratic {k} (by decide) i b hb")
    lines += [f"  rw [{w}translation_four_sum X]", split]
    for u in range(len(curves)):
        simps = [f"splits{u}", f"← native_loop_three i _ b{u} member{u}"]
        for v in sorted({0, u}):
            simps += [f"← native_loop_two i _ b{v} member{v}", f"← native_loop_one i _ b{v} member{v}",
                      f"← native_translation_low 2 (by decide) _ b{v} member{v}",
                      f"← native_translation_quadratic 3 (by decide) _ b{v} member{v}"]
        which = "which0" if not u else f"which0, which{u}"
        lines += ["  · simp only [" + ",\n      ".join(simps) + "]",
                  f"    simp only [T, R, select, {which}]",
                  "    fin_cases i <;> native_arith"]
    return lines


def certificate_source(packet, raw):
    """Retain both the supplied and independently reconstructed coefficient tables."""
    marker = "-- CUBIC NATIVE BINDING"
    source, ns = exchange.lean_source(packet, raw, certification=marker)
    body = binding.binding_declarations(packet, decode(raw), source, cubic=cubic_binding)
    end = "".join(f"#print axioms {ns}.{name}\n" for name in AUDITS)
    return IMPORTS + binding.IMPORTS + source.replace(marker, body + "\n" + COMPARISONS) + end, ns


def prepare(target, raw, *, expected_sha256=None):
    """Validate provenance, full curve window and exact candidate before Lean replay."""
    digest = sha(raw)
    require(expected_sha256 is None or expected_sha256 == digest, "Wrong calibration digest")
    packet = cubic.check_native(target, raw)
    request = packet["request"]
    source, ns = certificate_source(packet, raw)
    audits = [(ns, exchange.audited_theorems(request["order"]) + AUDITS)]
    receipt = {"target": target, "energy_bound": request["energy_bound"], "classes": request["classes"],
               "order": request["order"], "calibration_sha256": digest, "namespace": ns,
               "provenance": packet["calibration_source"]["declared_provenance"],
               "geometric_comparison": "required"}
    return source, audits, receipt


def replay(target, raw, *, output=None, expected_sha256=None):
    source, audits, receipt = prepare(target, raw, expected_sha256=expected_sha256)
    with tempfile.TemporaryDirectory(prefix="gkm-cubic-") as tmp:
        verify_stage(Path(tmp), "Cubic", source, audits)
    if output:
        output.write_text(source)
    return dict(receipt, status="kernel_checked", lean_sha256=sha(source.encode()),
                audited_theorems=sum(len(names) for _, names in audits),
                theorems={owner: names for owner, names in audits})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("calibration", type=Path)
    parser.add_argument("--target", required=True, choices=sorted(cubic.ENERGY))
    parser.add_argument("--expected-sha256", help="Pin the exact calibration file")
    parser.add_argument("--lean-output", type=Path)
    args = parser.parse_args()
    try:
        if args.lean_output and args.lean_output.exists():
            require(not args.calibration.samefile(args.lean_output), "Use distinct calibration and Lean paths")
        result = replay(args.target, args.calibration.read_bytes(), output=args.lean_output,
                        expected_sha256=args.expected_sha256)
    except (OSError, ValueError, KeyError, TypeError, ArithmeticError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
