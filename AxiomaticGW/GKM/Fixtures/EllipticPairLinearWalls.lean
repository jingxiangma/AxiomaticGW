/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairLinearTrace

/-! # A single cotangent test as a sum over oriented primitive walls

Contract the two inverse legs and both moving insertions against the same
coordinate change. Its two endpoint signs are opposite, while reversal
changes the sign of the outgoing tangent and preserves the moving factor.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairLinearTrace

open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration
open EllipticPairFan EllipticPairCalibration FirstOrderFixedPoints
open PrimitiveCalibrationEdges (Active wall_endpoints tangent tangent_gap weight_inactive)
open PrimitiveElliptic (moving off_diagonal)
open BlowupQuantumIdempotents (Index Direction)

variable (X : SurfaceTarget) (d : Direction X) (A B : Index X → Coefficient)

private theorem displacement (i : Index X) :
    ∑ j, moving X d (Pi.single j 1) i * (A j - A i) = moving X d A i := by
  have row (p : Pair (Index X)) (u v : Coefficient) :
      ∑ j, u * p.diff (Pi.single j 1) * v * (A j - A i) = u * p.diff A * v := by
    simp only [Pair.diff, Pi.single_apply, mul_sub, mul_ite, ite_mul, mul_one, mul_zero,
      zero_mul, sub_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  simp only [moving, changeOfBasis, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ row _ _ _

private def endpoint (i j : Index X) : Coefficient :=
  ((request X).euler i / gap X d i j - (request X).tangentSum i) *
    ((A j - A i) * B i + (B j - B i) * A i)

private theorem endpoint_self (i : Index X) : endpoint X d A B i i = 0 := by
  simp only [endpoint, sub_self, zero_mul, zero_add, mul_zero]

private theorem row_eq (i : Index X) :
    (∑ j, PrimitiveLoopTranslation.offDiagonal X d i j *
      ((A i - A j) * B i + (B i - B j) * A i)) +
      12 * (EllipticClassicalDiagonal.diagonal X i *
        (moving X d A i * B i + moving X d B i * A i)) =
      ∑ j, ((request X).euler i)⁻¹ * moving X d (Pi.single j 1) i * endpoint X d A B i j := by
  rw [← displacement X d A i, ← displacement X d B i, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    simp only [endpoint_self, sub_self, zero_mul, mul_zero, add_zero]
  rw [off_diagonal X d i j hij, EllipticClassicalDiagonal.diagonal, endpoint]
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

/-- The linear loop and moving classical Hodge correction give the sum of
both elliptic endpoint choices over every wall of the requested curve class. -/
theorem walls :
    ((orientations X d).map (wall X d A B)).sum = value X d A B := by
  have he (i : Index X) : (request X).euler i ≠ 0 := by
    simpa only [request_eq] using (presentation X).euler_ne i
  rw [value, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [row_eq X d A B]
  unfold moving
  rw [PrimitiveFourPoint.endpoint_contraction _ he _ _ d (endpoint X d A B),
    Fin.sum_univ_three, add_div, add_div]
  simp only [orientations, List.map_append, List.sum_append, onWall_sum]

end AxiomaticGW.GKM.EllipticPairLinearTrace
