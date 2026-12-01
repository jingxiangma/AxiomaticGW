/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCalibrationEdges
public import AxiomaticGW.GKM.SurfaceLocalizationVertex

/-! # Localization of two labelled descendants at primitive degree

The two marks either lie on opposite ends of the unique unramified edge or
collide on a contracted three-point rational vertex. The latter has dimension
zero. The four placements determine both cotangent powers at once.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCalibrationPowers
open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration
open PrimitiveCalibrationEdges FirstOrderFixedPoints CalibrationSpectrum Matrix
open BlowupQuantumIdempotents (Direction Index)

variable {K : Type*} [Field K]

/-- Four assignments to the two ordered ends. The zero powers at a collision
record the dimension of the attached three-point component. -/
def placements (E w : K) (p q : ℕ) (al ar bl br : K) : K :=
  E * (al * br * (-w)^p * w^q + ar * bl * w^p * (-w)^q -
    (al * bl + ar * br) * 0^p * 0^q)

section
variable [DecidableEq K] (seed : ↥GenusTwoVertexHodgeReduction.seeds → ℚ)
variable (u v w : K) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
include hu hv hw

/-- The two unstable source conventions and the stable three-point source are
all evaluated with the same outgoing flag, tangent Euler class and native factor. -/
theorem vertex_factors (p q : ℕ) :
    SurfaceLocalizationVertex.factor? seed 0 [] u v [w] = some (w / (u*v)) ∧
    SurfaceLocalizationVertex.factor? seed 0 [p] u v [w] = some ((-w)^p / (u*v)) ∧
    SurfaceLocalizationVertex.factor? seed 0 [p,q] u v [w] =
      some (0^p * 0^q / ((u*v)*w)) := by
  constructor
  · simp [SurfaceLocalizationVertex.factor?, hu, hv, hw.symm]
  constructor
  · simp [SurfaceLocalizationVertex.factor?, hu, hv, hw.symm]
  · cases p <;> cases q <;>
      simp [SurfaceLocalizationVertex.factor?, hu, hv, hw.symm,
        RationalLocalizationVertex.closed, Fin.sum_univ_succ, Fin.prod_univ_succ,
        _root_.mul_inv_rev, div_eq_mul_inv, mul_comm]

end

/-- Both endpoint Euler factors cancel in the product of the source vertices.
The opposite flag sign also enters the empty endpoint at a collision. -/
theorem factors_eq_placements (E w leftEuler rightEuler : K) (hw : w ≠ 0)
    (hl : leftEuler ≠ 0) (hr : rightEuler ≠ 0) (p q : ℕ) (al ar bl br : K) :
    E * (leftEuler * rightEuler) *
      (al*br*((-w)^p/leftEuler)*(w^q/rightEuler) +
       ar*bl*((-w)^q/leftEuler)*(w^p/rightEuler) +
       al*bl*(0^p*0^q/(leftEuler*w))*(-w/rightEuler) +
       ar*br*(w/leftEuler)*(0^p*0^q/(rightEuler*(-w)))) =
    placements E w p q al ar bl br := by
  unfold placements
  field_simp
  ring

variable (X : SurfaceTarget) (d : Direction X)

/-- The sum over the actual primitive walls, including all four labelled placements. -/
def localization (p q : ℕ) (a b : Index X → Coefficient) : Coefficient :=
  ∑ t, if Active X d t then
    let v := (presentation X).pairs t
    let w := PrimitiveCalibrationEdges.tangent X t
    placements ((presentation X).weights d t * w) w p q
      (a v.left) (a v.right) (b v.left) (b v.right)
    else 0

private theorem gap_reversed (i j : Index X) : gap X d j i = -gap X d i j := by
  unfold gap
  ring

private theorem gap_self (i : Index X) : gap X d i i = 0 := by
  simp only [gap, sub_self, zero_div]

private theorem on_wall (t : Fin 3) (h : Active X d t) (p q : ℕ) (i j : Index X) :
    let v := (presentation X).pairs t
    let w := PrimitiveCalibrationEdges.tangent X t
    let a : Index X → Coefficient := Pi.single i 1
    let b : Index X → Coefficient := Pi.single j 1
    placements ((presentation X).weights d t * w) w p q
      (a v.left) (a v.right) (b v.left) (b v.right) =
      (-gap X d i j)^p * (gap X d i j)^q *
        placements ((presentation X).weights d t * w) w 0 0
          (a v.left) (a v.right) (b v.left) (b v.right) := by
  let v := (presentation X).pairs t
  have hlr : v.left ≠ v.right := (wall_endpoints X t).2.2
  have hf : gap X d v.left v.right = PrimitiveCalibrationEdges.tangent X t :=
    (tangent_gap X d t h).symm
  have hb : gap X d v.right v.left = -PrimitiveCalibrationEdges.tangent X t := by
    rw [gap_reversed, hf]
  dsimp only
  rw [show (presentation X).pairs t = v by rfl]
  by_cases il : i = v.left <;> by_cases ir : i = v.right <;>
    by_cases jl : j = v.left <;> by_cases jr : j = v.right <;>
    simp_all only [ne_eq, eq_comm, not_false_eq_true, placements, Pi.single_eq_same,
      Pi.single_eq_of_ne, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add,
      zero_sub, sub_zero, sub_self, mul_neg, gap_self, neg_zero, pow_zero, neg_inj] <;>
    try rw [gap_reversed X d v.left v.right]
  all_goals try simp only [neg_neg]
  all_goals ring

/-- Each geometric two-point localization coefficient with powers p,q comes from
the primary scalar by the cotangent characters at its two ordered fixed points. -/
theorem all_powers (p q : ℕ) (i j : Index X) :
    localization X d p q (Pi.single i 1) (Pi.single j 1) =
      (-gap X d i j)^p * (gap X d i j)^q *
        localization X d 0 0 (Pi.single i 1) (Pi.single j 1) := by
  unfold localization
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs with h
  · exact on_wall X d t h p q i j
  · rw [mul_zero]

/-- The zero-power sum itself is the native primary calibration. It includes the
two colliding placements with their opposite signs. -/
theorem primary (i j : Index X) :
    localization X d 0 0 (Pi.single i 1) (Pi.single j 1) = fixedPaired X 0 d i j := by
  have hn : (energy X d : Coefficient) ≠ 0 := by exact_mod_cast (energy_pos X d).ne'
  apply mul_left_cancel₀ hn
  have hh := congrFun (congrFun (fixed_divisor_form X d) i) j
  rw [Matrix.smul_apply, smul_eq_mul] at hh
  rw [hh, localization, Finset.mul_sum]
  simp only [divisorForm, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
    edgeRow, Matrix.col_apply, Matrix.one_apply, Pair.diff]
  apply Finset.sum_congr rfl
  intro t _
  have col (s k : Index X) : (if s = k then (1 : Coefficient) else 0) =
      (Pi.single k 1 : Index X → Coefficient) s := by
    simp only [Pi.single_apply]
  simp only [col]
  split_ifs with h
  · have ht := tangent_gap X d t h
    rw [ht]
    unfold gap placements
    field_simp
    ring
  · rw [weight_inactive X d t h]
    ring

/-- Raised at the node, every actual fixed-locus sum is the predicted inverse-loop
coefficient. A positive power at the node contributes the additional signed gap. -/
theorem raised_coefficient (p q : ℕ) (i j : Index X) :
    (request X).euler i * localization X d p q (Pi.single i 1) (Pi.single j 1) =
      (-gap X d i j)^p * infinityCoefficient (fixedOperator X 0 d i j) (gap X d i j) q := by
  rw [all_powers, primary, infinityCoefficient, fixedOperator]
  ring

end AxiomaticGW.GKM.PrimitiveCalibrationPowers
