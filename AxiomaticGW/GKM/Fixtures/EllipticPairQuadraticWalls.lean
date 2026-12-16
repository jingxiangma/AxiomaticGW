/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairQuadraticTrace

/-! # The integrated elliptic primary as a sum over oriented walls

The second Taylor coefficient divides the first by the signed tangent
gap. Pair the resulting endpoint kernel with the moving projectors to
recover the edge factor and both choices of the elliptic endpoint.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairQuadraticTrace

open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration
open EllipticPairFan EllipticPairCalibration
open PrimitiveCalibrationEdges (Active wall_endpoints tangent tangent_gap weight_inactive)
open PrimitiveElliptic (moving off_diagonal)
open BlowupQuantumIdempotents (Index Direction)

variable (X : SurfaceTarget) (d : Direction X) (A B : Index X → Coefficient)

private def endpoint (i j : Index X) : Coefficient :=
  -((request X).euler i / gap X d i j ^ 2 - (request X).tangentSum i / gap X d i j) *
    ((A i - A j) * (B i - B j))

private theorem endpoint_self (i : Index X) : endpoint X d A B i i = 0 := by
  simp only [endpoint, sub_self, mul_zero]

private theorem entry (i j : Index X) :
    (PrimitiveTaylorTranslation.offDiagonal X d 2 i j +
      12 * EllipticClassicalDiagonal.diagonal X i * PrimitiveLoopTranslation.offDiagonal X d i j) *
      ((A i - A j) * (B i - B j)) =
      ((request X).euler i)⁻¹ * moving X d (Pi.single j 1) i * endpoint X d A B i j := by
  by_cases hij : i = j
  · subst j
    simp only [endpoint_self, sub_self, mul_zero]
  have hq : PrimitiveTaylorTranslation.offDiagonal X d 2 i j =
      PrimitiveLoopTranslation.offDiagonal X d i j / gap X d i j := by
    rw [PrimitiveTaylorTranslation.offDiagonal, if_neg hij, CalibrationSpectrum.taylorCoefficient,
      PrimitiveLoopTranslation.offDiagonal, if_neg hij, pow_succ]
    field_simp [gap_ne_zero X d i j hij]
  rw [hq, off_diagonal X d i j hij, EllipticClassicalDiagonal.diagonal, endpoint]
  have he := (presentation X).euler_ne i
  rw [request_eq] at he
  field_simp [he, gap_ne_zero X d i j hij]
  ring

private theorem onWall_sum (t : Fin 3) :
    ((onWall X d t).map (wall X d A B)).sum =
      let p := (presentation X).pairs t
      (presentation X).weights d t *
        ((endpoint X d A B p.left p.right - endpoint X d A B p.left p.left) +
          (endpoint X d A B p.right p.right - endpoint X d A B p.right p.left)) / 24 := by
  obtain ⟨hl, hr, hne⟩ := wall_endpoints X t
  by_cases h : Active X d t
  · have hg (i j : Index X) : gap X d j i = -gap X d i j := by unfold gap; ring
    simp only [onWall, if_pos h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, wall, elliptic, opposite, Bool.false_eq_true, ↓reduceIte, hl, hr,
      tangent_gap X d t h, endpoint_self, sub_zero, zero_sub]
    rw [endpoint, endpoint, hg ((presentation X).pairs t).left ((presentation X).pairs t).right]
    field_simp [gap_ne_zero X d _ _ hne]
    ring
  · simp only [onWall, if_neg h, List.map_nil, List.sum_nil, weight_inactive X d t h,
      zero_mul, zero_div]

/-- The quadratic and Bernoulli corrections give the integrated localization
sum with all labelled orientations in the specified primitive curve class. -/
theorem walls :
    ((orientations X d).map (wall X d A B)).sum = value X d A B := by
  have he (i : Index X) : (request X).euler i ≠ 0 := by
    simpa only [request_eq] using (presentation X).euler_ne i
  simp only [value, entry X d A B, moving]
  rw [PrimitiveFourPoint.endpoint_contraction _ he _ _ d (endpoint X d A B),
    Fin.sum_univ_three, add_div, add_div]
  simp only [orientations, List.map_append, List.sum_append, onWall_sum]

end AxiomaticGW.GKM.EllipticPairQuadraticTrace
