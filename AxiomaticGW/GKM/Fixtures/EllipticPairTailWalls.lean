/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairTailTrace

/-! # Off-diagonal loop trace on the rational tail

In either orientation the sign of the tangent in the smoothing
denominator is squared. The two endpoint contributions therefore
depend on both Euler factors.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairTailTrace

open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration
open EllipticPairFan EllipticPairCalibration
open PrimitiveCalibrationEdges (Active wall_endpoints tangent tangent_gap weight_inactive)
open PrimitiveElliptic (moving off_diagonal)
open BlowupQuantumIdempotents (Index Direction)

variable (X : SurfaceTarget) (d : Direction X) (A B : Index X → Coefficient)

private def endpoint (i j : Index X) : Coefficient :=
  -(request X).euler i / gap X d i j * ((A i - A j) * (B i - B j))

private theorem endpoint_self (i : Index X) : endpoint X d A B i i = 0 := by
  simp only [endpoint, sub_self, mul_zero]

private theorem entry (i j : Index X) :
    PrimitiveLoopTranslation.offDiagonal X d i j * ((A i - A j) * (B i - B j)) =
      ((request X).euler i)⁻¹ * moving X d (Pi.single j 1) i * endpoint X d A B i j := by
  by_cases hij : i = j
  · subst j
    simp only [endpoint_self, sub_self, mul_zero]
  rw [off_diagonal X d i j hij, endpoint]
  have he := (presentation X).euler_ne i
  rw [request_eq] at he
  field_simp [he, gap_ne_zero X d i j hij]

private theorem onWall_sum (t : Fin 3) :
    ((onWall X d t).map (wall X d A B)).sum =
      let p := (presentation X).pairs t
      (presentation X).weights d t *
        ((endpoint X d A B p.left p.right - endpoint X d A B p.left p.left) +
          (endpoint X d A B p.right p.right - endpoint X d A B p.right p.left)) := by
  obtain ⟨hl, hr, hne⟩ := wall_endpoints X t
  by_cases h : Active X d t
  · have hg (i j : Index X) : gap X d j i = -gap X d i j := by unfold gap; ring
    simp only [onWall, if_pos h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, wall, elliptic, opposite, Bool.false_eq_true, ↓reduceIte, hl, hr,
      tangent_gap X d t h, endpoint_self, sub_zero, zero_sub]
    rw [endpoint, endpoint, hg ((presentation X).pairs t).left ((presentation X).pairs t).right]
    field_simp [gap_ne_zero X d _ _ hne]
  · simp only [onWall, if_neg h, List.map_nil, List.sum_nil, weight_inactive X d t h, zero_mul]

/-- Summing both elliptic endpoint choices recovers the tail coefficient
of the off-diagonal loop in the moving basis. -/
theorem walls :
    ((orientations X d).map (wall X d A B)).sum = value X d A B := by
  have he (i : Index X) : (request X).euler i ≠ 0 := by
    simpa only [request_eq] using (presentation X).euler_ne i
  simp only [value, entry X d A B, moving]
  rw [PrimitiveFourPoint.endpoint_contraction _ he _ _ d (endpoint X d A B),
    Fin.sum_univ_three]
  simp only [orientations, List.map_append, List.sum_append, onWall_sum]

end AxiomaticGW.GKM.EllipticPairTailTrace
