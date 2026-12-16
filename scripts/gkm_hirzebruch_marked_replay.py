#!/usr/bin/env python3
"""Compare the F1 genus-two 2E fixed loci with the submitted cubic packet offline.

Build both input modules in a fresh directory. Only their kernel-checked
declarations enter the comparison. The source archive is primary because the
cotangent test on the stabilized class is applied after summing the graphs.
"""

import argparse
import json
from pathlib import Path
import tempfile

import gkm_hirzebruch_marked_binding as marked
import gkm_hirzebruch_marked_factors as factors
import gkm_hirzebruch_two_cubic_binding as cubic
import gkm_primitive_cubic_replay as primitive
from gkm_packet_descendant import verify_stage
from gkm_semisimple_action import decode, sha


# Fixed reference for the lower rows. The submitted calibration is checked separately.
PRIMITIVE_SHA256 = "d2e8fd65c3a3d73361ecefc3e0d5edf64707343e93de001fbadfa2265657b30f"

AUDITS = ("restrictions", "fixed_sum", "degree_zero", "tested_class", "checked_of_wdvv",
          "degree_one", "tested_linear", "linear_checked_of_wdvv",
          "quadratic_difference", "cubic_difference",
          "degree_two", "tested_quadratic", "quadratic_checked_of_wdvv",
          "fixed_cubic", "packet_cubic", "ray_support", "restrict_cubic", "line_point_entries",
          "line_point_through_three", "line_point_checked_of_wdvv",
          "cubic_entries", "through_three", "tested_cubic", "cubic_checked_of_wdvv",
          "lower_rows", "submitted_through_three", "submitted_class", "submitted_checked_of_wdvv")

COMPARISON = """import HirzebruchCubic
import HirzebruchMarked
import HirzebruchColumns
import HirzebruchPrimitive
import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedSubmitted
import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedCubic
import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedCubicSupport
import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedHigher

namespace OWNER
open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients
open CUBIC (certified frameCertified marked_scalar_entry marked_linear_entry marked_quadratic_entry)
open MARKED (amp ins graph_constant marked_image insertions)
noncomputable section

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "st" => GenusTwoLocalizationClass.stable 1

open _root_.AxiomaticGW.GKM.HirzebruchTwoMarkedRay (Wall Supported)

private theorem outside {i : Fin 4} (h : ¬ Wall i) : i = 0 ∨ i = 2 := by
  unfold Wall at h
  omega

set_option maxHeartbeats 1500000 in
/-- On the exceptional ray only the two wall projectors move. -/
theorem ray_support : Supported CUBIC.P CUBIC.norm CUBIC.inverseNorm CUBIC.R CUBIC.T where
  metric i hi := by
    rcases outside hi with rfl | rfl <;> exact ⟨rfl, rfl⟩
  inverse i hi := by
    rcases outside hi with rfl | rfl <;> exact ⟨rfl, rfl⟩
  translation n hn i hi := by
    rcases outside hi with rfl | rfl <;> interval_cases n <;> exact ⟨rfl, rfl⟩
  basis i hi t := by
    rcases outside hi with rfl | rfl <;> fin_cases t <;> exact ⟨rfl, rfl⟩
  restrict i hi t ht := by
    rcases hi with rfl | rfl <;> rcases ht with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  loop n hn i j hi hj := by
    rcases outside hi with rfl | rfl <;> rcases outside hj with rfl | rfl <;>
      interval_cases n <;> exact ⟨rfl, rfl⟩
  cross n hn i j hij := by
    by_cases hi : Wall i
    · have hj : ¬ Wall j := fun h ↦ hij (iff_of_true hi h)
      rcases hi with rfl | rfl <;> rcases outside hj with rfl | rfl <;>
        interval_cases n <;> exact ⟨rfl, rfl, rfl⟩
    · have hj : Wall j := Classical.byContradiction fun h ↦ hij (iff_of_false hi h)
      rcases outside hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        interval_cases n <;> exact ⟨rfl, rfl, rfl⟩

/-- At 2E only the two wall colors of the submitted jet can contribute. -/
theorem restrict_cubic (j : Fin 4) (d : Fin 49) :
    HirzebruchTwoMarkedJetCubic.entry CUBIC.P CUBIC.norm CUBIC.inverseNorm CUBIC.R CUBIC.T j d =
      HirzebruchTwoMarkedCubicSupport.restrictedEntry CUBIC.P CUBIC.norm CUBIC.inverseNorm
        CUBIC.R CUBIC.T j d :=
  HirzebruchTwoMarkedCubicSupport.entry_restrict ray_support j d

/-- The pullback line and the point have zero restriction along the exceptional wall. -/
theorem line_point_entries (j : Fin 4) (hj : j = 1 ∨ j = 3) (d : Fin 49) :
    HirzebruchTwoMarkedJetCubic.entry CUBIC.P CUBIC.norm CUBIC.inverseNorm CUBIC.R CUBIC.T j d =
      HirzebruchTwoMarkedCubicWeights.weights (Pi.single j 1) d := by
  rw [HirzebruchTwoMarkedCubicSupport.entry_zero ray_support j hj,
    HirzebruchTwoMarkedCubicSupport.weights_zero j hj]

/-- All 196 coefficients of the submitted packet on the four flat basis states. -/
theorem cubic_entries (j : Fin 4) (d : Fin 49) :
    HirzebruchTwoMarkedJetCubic.entry CUBIC.P CUBIC.norm CUBIC.inverseNorm CUBIC.R CUBIC.T j d =
      HirzebruchTwoMarkedCubicWeights.weights (Pi.single j 1) d :=
  HirzebruchTwoMarkedCubicSupport.complete ray_support CUBIC.Columns.restricted_entries j d

set_option maxHeartbeats 2000000 in
/-- Bind the lower moving frame and positive loop rows of the submitted packet
to the canonical primitive window. Inverses and translations follow from the jet laws. -/
theorem lower_rows : HirzebruchTwoMarkedLower.Agrees CUBIC.norm CUBIC.P CUBIC.R where
  norm i b hb := by
    rw [← PRIMITIVE.native_norm i b hb]
    rw [PRIMITIVE.bounded_frame] at hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> fin_cases i <;> rfl
  forward i j b hb := by
    rw [← PRIMITIVE.native_forward i j b hb]
    rw [PRIMITIVE.bounded_frame] at hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> fin_cases i <;> fin_cases j <;> rfl
  loop n hn hn' i j b hb := by
    rw [← PRIMITIVE.native_loop n hn' i j b hb]
    rw [PRIMITIVE.bounded_frame] at hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> interval_cases n <;> fin_cases i <;> fin_cases j <;> rfl

theorem restrictions (r : Bool) (i : Fin 15) (j : Fin 4) :
    ins r i j = SurfaceFrames.OneBlowup.request.restrictions
      (HirzebruchTwoMarkedSum.image r i) j := by
  rw [insertions, marked_image]
  rfl

variable {C : StableCurveCohomology Coefficient}
    {P : PsiClasses C} {I : StableCurveIntegration C}
    {F : CurveClassCohFT Coefficient (Fin 4 → Coefficient) (X).Curve (X).effective C}
    (G : PrimitiveCubicRealization.Geometry X F P I)
    (D : ConnectedDegreeZero C) (Z : StrataRealization C 2 (Fin 1))
    (hf : Z.map (StrataModule.basis (TautologicalStratum.fundamental 2 (Fin 1) st)) = 1)

local notation "native" => HirzebruchTwoMarkedLoci.fromRows G.elliptic.forget P G.elliptic.sep G.elliptic.irr F amp ins
local notation "packet" => frameCertified.flatTensor certified β HirzebruchTwoWindow.double_mem 2 Z
local notation "pr₀" => EvenGradedAlgebra.projZeroAlgHom (C.H 2 (Fin 1))

theorem fixed_sum (a : Fin 4 → Coefficient) : native a = HirzebruchTwoMarkedComparison.fan G a :=
  HirzebruchTwoMarkedComparison.rows_eq G amp ins graph_constant restrictions a

include D hf in
theorem degree_zero (a : Fin 4 → Coefficient) :
    pr₀ (native a) = pr₀ (packet (fun _ ↦ a)) := by
  rw [fixed_sum G a]
  exact HirzebruchTwoMarkedComparison.projected G D frameCertified certified marked_scalar_entry Z hf a

include D hf in
theorem tested_class (a : Fin 4 → Coefficient) (r : ℕ) (hr : 4 ≤ r) :
    native a * P.monomial 2 _ st (fun _ ↦ r) =
      packet (fun _ ↦ a) * P.monomial 2 _ st (fun _ ↦ r) := by
  rw [fixed_sum G a]
  exact HirzebruchTwoMarkedComparison.tested G D frameCertified certified marked_scalar_entry Z hf a r hr

include D in
/-- Virtual localization uses the submitted graph terms. The conclusion
specializes the integral of the submitted jet with the reduced tails. -/
theorem checked_of_wdvv
    {Ω : GromovWittenTheory ℚ (SurfaceCohomology (X).blowups) (X).Curve
      (X).effective G.single.curves}
    {M : StableMapDescendants Ω} {U : UnstableDescendantConventions M G.single.integration}
    {W : StableMapIntersection U} {Tst : StableMapStabilization W} :
    type_of% (HirzebruchTwoMarkedComparison.checked_of_wdvv (Tst := Tst) G D amp ins graph_constant
      restrictions frameCertified certified marked_scalar_entry) :=
  HirzebruchTwoMarkedComparison.checked_of_wdvv (Tst := Tst) G D amp ins graph_constant
    restrictions frameCertified certified marked_scalar_entry

variable (hd : ∀ i, HirzebruchTwoMarkedElliptic.Disjoint F i)
    {A : ∀ g S, [Fintype S] → StrataRealization C g S}
    (L : GiventalKappaRealization.Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)
    (hA : MarkedProjectorComparison.Compatible G (A 2 (Fin 1)))

local notation "pr₁" => HirzebruchTwoMarkedDegree.part 1
local notation "pr₂" => HirzebruchTwoMarkedDegree.part 2
local notation "tensor" => frameCertified.flatTensor certified β HirzebruchTwoWindow.double_mem 2 (A 2 (Fin 1))

include hd L hA

theorem degree_one (a : Fin 4 → Coefficient) :
    pr₁ (native a) = pr₁ (tensor (fun _ ↦ a)) := by
  rw [fixed_sum G a]
  exact HirzebruchTwoMarkedLinear.linear G frameCertified certified hd marked_linear_entry L hA a

theorem degree_two (a : Fin 4 → Coefficient) :
    pr₂ (native a) = pr₂ (tensor (fun _ ↦ a)) := by
  rw [fixed_sum G a]
  exact HirzebruchTwoMarkedQuadratic.quadratic G frameCertified certified hd marked_quadratic_entry L hA a

/-- Fixed-locus side of the cubic comparison, with the two elliptic
corrections realized in the archived relation presentation. -/
theorem fixed_cubic (a : Fin 4 → Coefficient) :
    HirzebruchTwoMarkedDegree.part 3 (native a) =
      ∑ d : Fin 49, HirzebruchTwoMarkedCubicWeights.weights a d •
        (A 2 (Fin 1)).map (StrataModule.basis (GenusTwoClassicalCubicRows.columns d)) := by
  rw [fixed_sum G a]
  exact HirzebruchTwoMarkedFanCubic.cubic a G hd L hA

omit hd hA in
/-- Packet side, in the identical ordered frame. Comparing its entries
with the fixed formula requires separate scalar proofs. -/
theorem packet_cubic (j : Fin 4) :
    HirzebruchTwoMarkedDegree.part 3 (tensor (fun _ ↦ Pi.single j 1)) =
      ∑ d : Fin 49, HirzebruchTwoMarkedJetCubic.entry CUBIC.P CUBIC.norm CUBIC.inverseNorm
        CUBIC.R CUBIC.T j d •
        (A 2 (Fin 1)).map (StrataModule.basis (GenusTwoClassicalCubicRows.columns d)) :=
  HirzebruchTwoMarkedJetCubic.cubic frameCertified certified L j

/-- Keep the finite difference formulas alongside the proved projections. -/
theorem quadratic_difference :
    type_of% (HirzebruchTwoMarkedHigher.quadratic amp ins G hd L hA frameCertified certified) :=
  HirzebruchTwoMarkedHigher.quadratic amp ins G hd L hA frameCertified certified

theorem cubic_difference :
    type_of% (HirzebruchTwoMarkedHigher.cubic amp ins G hd L hA frameCertified certified) :=
  HirzebruchTwoMarkedHigher.cubic amp ins G hd L hA frameCertified certified

include D

/-- The two zero restrictions give a class comparison before testing. -/
theorem line_point_through_three (j : Fin 4) (hj : j = 1 ∨ j = 3) (n : ℕ) (hn : n ≤ 3) :
    HirzebruchTwoMarkedDegree.part n (native (Pi.single j 1)) =
      HirzebruchTwoMarkedDegree.part n (tensor (fun _ ↦ Pi.single j 1)) := by
  rw [fixed_sum G]
  exact HirzebruchTwoMarkedCubic.through_three_basis G D frameCertified certified marked_scalar_entry hd
    marked_linear_entry marked_quadratic_entry L hA j (line_point_entries j hj) n hn

theorem line_point_checked_of_wdvv
    {Ω : GromovWittenTheory ℚ (SurfaceCohomology (X).blowups) (X).Curve
      (X).effective G.single.curves}
    {M : StableMapDescendants Ω} {U : UnstableDescendantConventions M G.single.integration}
    {W : StableMapIntersection U} {Tst : StableMapStabilization W}
    (j : Fin 4) (hj : j = 1 ∨ j = 3) :
    type_of% (HirzebruchTwoMarkedCubic.checked_of_wdvv (Tst := Tst) G D amp ins graph_constant
      restrictions frameCertified certified marked_scalar_entry hd marked_linear_entry marked_quadratic_entry
      L hA j (line_point_entries j hj)) :=
  HirzebruchTwoMarkedCubic.checked_of_wdvv (Tst := Tst) G D amp ins graph_constant
    restrictions frameCertified certified marked_scalar_entry hd marked_linear_entry marked_quadratic_entry
    L hA j (line_point_entries j hj)

/-- All four graded components agree for arbitrary flat inputs before integration. -/
theorem through_three (a : Fin 4 → Coefficient) (n : ℕ) (hn : n ≤ 3) :
    HirzebruchTwoMarkedDegree.part n (native a) =
      HirzebruchTwoMarkedDegree.part n (tensor (fun _ ↦ a)) := by
  rw [fixed_sum G a]
  exact HirzebruchTwoMarkedCubic.through_three G D frameCertified certified marked_scalar_entry hd
    marked_linear_entry marked_quadratic_entry cubic_entries L hA a n hn

theorem tested_cubic (a : Fin 4 → Coefficient) (r : ℕ) (hr : 0 < r) :
    native a * P.monomial 2 _ st (fun _ ↦ r) =
      tensor (fun _ ↦ a) * P.monomial 2 _ st (fun _ ↦ r) := by
  rw [fixed_sum G a]
  exact HirzebruchTwoMarkedCubic.tested G D frameCertified certified marked_scalar_entry hd
    marked_linear_entry marked_quadratic_entry cubic_entries L hA a r hr

/-- At every positive power, specialize the full reduced integral under
the virtual pushforward and ordinary base-change hypotheses. -/
theorem cubic_checked_of_wdvv
    {Ω : GromovWittenTheory ℚ (SurfaceCohomology (X).blowups) (X).Curve
      (X).effective G.single.curves}
    {M : StableMapDescendants Ω} {U : UnstableDescendantConventions M G.single.integration}
    {W : StableMapIntersection U} {Tst : StableMapStabilization W} (j : Fin 4) :
    type_of% (HirzebruchTwoMarkedCubic.checked_of_wdvv (Tst := Tst) G D amp ins graph_constant
      restrictions frameCertified certified marked_scalar_entry hd marked_linear_entry marked_quadratic_entry
      L hA j (cubic_entries j)) :=
  HirzebruchTwoMarkedCubic.checked_of_wdvv (Tst := Tst) G D amp ins graph_constant
    restrictions frameCertified certified marked_scalar_entry hd marked_linear_entry marked_quadratic_entry
    L hA j (cubic_entries j)

/-- Truncated virtual localization identifies the actual four retained
graded components with the submitted tensor, before integration. -/
theorem submitted_through_three (a : Fin 4 → Coefficient)
    (hvl : ∀ n ≤ 3, HirzebruchTwoMarkedDegree.part n (F.omega 2 _ st β (fun _ ↦ a)) =
      HirzebruchTwoMarkedDegree.part n (native a)) (n : ℕ) (hn : n ≤ 3) :
    HirzebruchTwoMarkedDegree.part n (F.omega 2 _ st β (fun _ ↦ a)) =
      HirzebruchTwoMarkedDegree.part n (tensor (fun _ ↦ a)) :=
  HirzebruchTwoMarkedSubmitted.virtual_through_three G D amp ins graph_constant restrictions
    frameCertified certified marked_scalar_entry hd marked_linear_entry marked_quadratic_entry
    cubic_entries L hA a hvl n hn

/-- Keep the geometric final primary. The other graph tensors use the submitted jet,
with attaching states supplied by the separate two-point calculation. -/
theorem submitted_class :
    type_of% (HirzebruchTwoMarkedSubmitted.assembled_eq G D amp ins graph_constant restrictions
      frameCertified certified lower_rows marked_scalar_entry hd marked_linear_entry
      marked_quadratic_entry cubic_entries L hA) :=
  HirzebruchTwoMarkedSubmitted.assembled_eq G D amp ins graph_constant restrictions
    frameCertified certified lower_rows marked_scalar_entry hd marked_linear_entry
    marked_quadratic_entry cubic_entries L hA

/-- All three curve rows in the traced expression come from the submitted jet. -/
theorem submitted_checked_of_wdvv
    {Ω : GromovWittenTheory ℚ (SurfaceCohomology (X).blowups) (X).Curve
      (X).effective G.single.curves}
    {M : StableMapDescendants Ω} {U : UnstableDescendantConventions M G.single.integration}
    {W : StableMapIntersection U} {Tst : StableMapStabilization W} :
    type_of% (HirzebruchTwoMarkedSubmitted.checked_of_wdvv (Tst := Tst) G D amp ins graph_constant
      restrictions frameCertified certified lower_rows marked_scalar_entry hd marked_linear_entry
      marked_quadratic_entry cubic_entries L hA) :=
  HirzebruchTwoMarkedSubmitted.checked_of_wdvv (Tst := Tst) G D amp ins graph_constant
    restrictions frameCertified certified lower_rows marked_scalar_entry hd marked_linear_entry
    marked_quadratic_entry cubic_entries L hA

theorem tested_linear (a : Fin 4 → Coefficient) (r : ℕ) (hr : 3 ≤ r) :
    native a * P.monomial 2 _ st (fun _ ↦ r) =
      tensor (fun _ ↦ a) * P.monomial 2 _ st (fun _ ↦ r) := by
  rw [fixed_sum G a]
  exact HirzebruchTwoMarkedLinear.tested G D frameCertified certified marked_scalar_entry hd
    marked_linear_entry L hA a r hr

theorem linear_checked_of_wdvv
    {Ω : GromovWittenTheory ℚ (SurfaceCohomology (X).blowups) (X).Curve
      (X).effective G.single.curves}
    {M : StableMapDescendants Ω} {U : UnstableDescendantConventions M G.single.integration}
    {W : StableMapIntersection U} {Tst : StableMapStabilization W} :
    type_of% (HirzebruchTwoMarkedLinear.checked_of_wdvv (Tst := Tst) G D amp ins graph_constant
      restrictions frameCertified certified marked_scalar_entry hd marked_linear_entry L hA) :=
  HirzebruchTwoMarkedLinear.checked_of_wdvv (Tst := Tst) G D amp ins graph_constant
    restrictions frameCertified certified marked_scalar_entry hd marked_linear_entry L hA

theorem tested_quadratic (a : Fin 4 → Coefficient) (r : ℕ) (hr : 2 ≤ r) :
    native a * P.monomial 2 _ st (fun _ ↦ r) =
      tensor (fun _ ↦ a) * P.monomial 2 _ st (fun _ ↦ r) := by
  rw [fixed_sum G a]
  exact HirzebruchTwoMarkedQuadratic.tested G D frameCertified certified marked_scalar_entry hd
    marked_linear_entry marked_quadratic_entry L hA a r hr

theorem quadratic_checked_of_wdvv
    {Ω : GromovWittenTheory ℚ (SurfaceCohomology (X).blowups) (X).Curve
      (X).effective G.single.curves}
    {M : StableMapDescendants Ω} {U : UnstableDescendantConventions M G.single.integration}
    {W : StableMapIntersection U} {Tst : StableMapStabilization W} :
    type_of% (HirzebruchTwoMarkedQuadratic.checked_of_wdvv (Tst := Tst) G D amp ins graph_constant
      restrictions frameCertified certified marked_scalar_entry hd marked_linear_entry marked_quadratic_entry L hA) :=
  HirzebruchTwoMarkedQuadratic.checked_of_wdvv (Tst := Tst) G D amp ins graph_constant
    restrictions frameCertified certified marked_scalar_entry hd marked_linear_entry marked_quadratic_entry L hA

"""


def prepare(calibration, archive, *, calibration_sha256=None, archive_sha256=None):
    """Require the same complete F1 window and preserve both original byte digests."""
    jet, jet_audits, jet_info = cubic.prepare(calibration, calibration_sha256=calibration_sha256)
    loci, loci_audits, loci_info = marked.prepare(
        archive, request=decode(calibration)["request"], archive_sha256=archive_sha256)
    reference = primitive.cubic.serialized(primitive.cubic.calibration("X1"))
    prim, prim_audits, prim_info = primitive.prepare("X1", reference, expected_sha256=PRIMITIVE_SHA256)
    digest = sha((jet_info["calibration_sha256"] + loci_info["archive_sha256"]).encode())
    owner = "AxiomaticGW.GKM.ImportedHirzebruchComparison_" + digest[:16]
    source = (COMPARISON.replace("OWNER", owner).replace("CUBIC", jet_audits[0][0])
              .replace("MARKED", loci_audits[0][0]).replace("PRIMITIVE", prim_audits[0][0]))
    source += "".join(f"#print axioms {owner}.{name}\n" for name in AUDITS) + f"end\nend {owner}\n"
    products = list(factors.factor_stages(calibration, jet_audits[0][0]))
    columns = factors.column_stage(jet_audits[0][0], products)
    stages = [("HirzebruchCubic", jet, jet_audits), ("HirzebruchMarked", loci, loci_audits),
              *products, columns, ("HirzebruchPrimitive", prim, prim_audits),
              ("Comparison", source, [(owner, AUDITS)])]
    receipt = {"calibration": jet_info, "fixed_loci": loci_info, "lower_reference": prim_info,
               "lean_sha256": {module: sha(src.encode()) for module, src, _ in stages},
               "target": "X1", "class": [2, 0], "genus": 2, "markings": 1,
               "projection_codimension": 3, "minimum_descendant_power": 1,
               "cubic_verified_basis_indices": [0, 1, 2, 3], "cubic_remaining_basis_indices": [],
               "cubic_scalar_checks_remaining": 0,
               "factor_coefficients": {"vertices": 78, "legs": 48, "edges": 66},
               "divisor_projector_disjointness": "required",
               "virtual_localization": "required", "ordinary_base_change": "required",
               "submitted_localization_degrees": [0, 1, 2, 3],
               **{name: owner + "." + name for name in AUDITS}}
    return stages, receipt


def replay(calibration, archive, output, **pins):
    """Write standalone proof sources only when every stage and axiom audit passed."""
    if output.exists():
        raise ValueError("Use a new output directory")
    stages, receipt = prepare(calibration, archive, **pins)
    checked = []
    with tempfile.TemporaryDirectory(prefix="gkm-marked-comparison-") as tmp:
        for module, source, audits in stages:
            verify_stage(Path(tmp), module, source, audits, save_object=module != "Comparison")
            checked.extend(ns + "." + name for ns, names in audits for name in names)
    output.mkdir()
    for module, source, _ in stages:
        (output / (module + ".lean")).write_text(source, encoding="utf-8")
    return dict(receipt, kernel_checked=checked)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("calibration", type=Path)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--calibration-sha256", required=True)
    parser.add_argument("--archive-sha256", required=True)
    parser.add_argument("--output", type=Path, required=True, help="New directory for all proof modules")
    args = parser.parse_args()
    try:
        receipt = replay(args.calibration.read_bytes(), args.archive.read_bytes(), args.output,
                         calibration_sha256=args.calibration_sha256, archive_sha256=args.archive_sha256)
    except (OSError, ValueError) as exc:
        parser.error(str(exc))
    print(json.dumps(receipt, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
