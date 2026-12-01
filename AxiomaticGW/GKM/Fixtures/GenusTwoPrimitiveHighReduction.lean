/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoPrimitiveHigh

/-! # Endpoint contractions for the four primitive genus-two rational tails -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GenusTwoPrimitiveHigh
open EquivariantCoefficients EquivariantCalibrationReplay
open PrimitiveCalibrationPowers (localization)
open EllipticClassicalDiagonal (tangent_ne_zero tangent_frame)
open GenusTwoClassicalAncestors (weight)
open BlowupQuantumIdempotents (Index Direction)

variable (X : SurfaceTarget)

/-- Raising the metric cancels the tangent denominators of all four Hodge moments. -/
theorem endpoint_weights (i : Index X) :
    let e := (request X).euler i
    let s := (request X).tangentSum i
    e * weight X i 4 = e^2/1152 ∧ e * weight X i 3 = -(e*s)/480 ∧
    e * weight X i 2 = 7*s^2/5760 ∧ e * weight X i 1 = -s/2880 := by
  have h (u v : Coefficient) (hu : u ≠ 0) (hv : v ≠ 0) :
      (u*v) * (u*v/1152) = (u*v)^2/1152 ∧
      (u*v) * (-(u+v)/480) = -((u*v)*(u+v))/480 ∧
      (u*v) * (7*(u*v)*(u⁻¹+v⁻¹)^2/5760) = 7*(u+v)^2/5760 ∧
      (u*v) * (-(u⁻¹+v⁻¹)/2880) = -(u+v)/2880 := by
    constructor
    · ring
    constructor
    · ring
    constructor
    all_goals field_simp [hu, hv]
    all_goals ring
  rw [(tangent_frame X i).1, (tangent_frame X i).2]
  exact h _ _ (tangent_ne_zero X i 0) (tangent_ne_zero X i 1)

/-- Exactly four endpoint functions enter, in descending cotangent degree. -/
theorem four_tails (d : Direction X) (m : ℕ) (j : Index X) :
    let e := (request X).euler
    let s := (request X).tangentSum
    let b := (request X).restrictions.col j
    value X d m j =
      localization X d 0 m (fun i ↦ (e i)^2/1152) b +
      localization X d 0 (m+1) (fun i ↦ -(e i*s i)/480) b +
      localization X d 0 (m+2) (fun i ↦ 7*(s i)^2/5760) b +
      localization X d 0 (m+3) (fun i ↦ -(s i)/2880) b := by
  rw [value_edges, Finset.sum_Ico_succ_top (by omega : m ≤ m+3),
    Finset.sum_Ico_succ_top (by omega : m ≤ m+2),
    Finset.sum_Ico_succ_top (by omega : m ≤ m+1), Finset.sum_Ico_succ_top (by omega : m ≤ m),
    Finset.Ico_self, Finset.sum_empty, zero_add]
  simp only [show m+4-m = 4 by omega, show m+4-(m+1) = 3 by omega,
    show m+4-(m+2) = 2 by omega, show m+4-(m+3) = 1 by omega,
    (endpoint_weights X _).1, (endpoint_weights X _).2.1,
    (endpoint_weights X _).2.2.1, (endpoint_weights X _).2.2.2]

/-- Four ordinary cotangent moments evaluated at a single oriented rational flag. -/
def endpoint (e s w : Coefficient) : Coefficient :=
  (5*e^2 - 12*e*s*w + 7*s^2*w^2 - 2*s*w^3)/5760

/-- A complete primitive wall, including both colliding placements at power five. -/
def highWall (E w el sl er sr bl br : Coefficient) (m : ℕ) : Coefficient :=
  E * (br*w^m*endpoint el sl w + bl*(-w)^m*endpoint er sr (-w) -
    0^m*(bl*el^2 + br*er^2)/1152)

private theorem placements_collect (E w el sl er sr bl br : Coefficient) (m : ℕ) :
    PrimitiveCalibrationPowers.placements E w 0 m (el^2/1152) (er^2/1152) bl br +
    PrimitiveCalibrationPowers.placements E w 0 (m+1) (-(el*sl)/480) (-(er*sr)/480) bl br +
    PrimitiveCalibrationPowers.placements E w 0 (m+2) (7*sl^2/5760) (7*sr^2/5760) bl br +
    PrimitiveCalibrationPowers.placements E w 0 (m+3) (-sl/2880) (-sr/2880) bl br =
    highWall E w el sl er sr bl br m := by
  simp only [PrimitiveCalibrationPowers.placements, highWall, endpoint, pow_zero, one_mul, mul_one,
    pow_succ, mul_zero, sub_zero]
  ring

/-- Each wall now appears only once, while the external cotangent power is arbitrary. -/
theorem value_walls (d : Direction X) (m : ℕ) (j : Index X) :
    value X d m j = ∑ t, if PrimitiveCalibrationEdges.Active X d t then
      let p := (SemisimpleCalibration.presentation X).pairs t
      let w := PrimitiveCalibrationEdges.tangent X t
      let r := request X
      highWall ((SemisimpleCalibration.presentation X).weights d t * w) w
        (r.euler p.left) (r.tangentSum p.left) (r.euler p.right) (r.tangentSum p.right)
        (r.restrictions p.left j) (r.restrictions p.right j) m
      else 0 := by
  rw [four_tails]
  simp only [localization, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : PrimitiveCalibrationEdges.Active X d t
  · simp only [if_pos h]
    exact placements_collect ..
  · simp only [if_neg h, add_zero]

end AxiomaticGW.GKM.GenusTwoPrimitiveHigh
