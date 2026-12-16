/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairRecursion
public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticCalibration
import AxiomaticGW.GKM.UnstableTailLocalization

/-! # The primitive two-marked elliptic fan against top cotangents

A cotangent monomial of total degree two kills every positive-degree
factor on the stabilized curve. The forgotten flag contributes κ₀ = 2
and the two split placements supply the changes of the two restrictions.
The result is the primitive variation of the fixed-point trace.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairPrimaryTop

open EquivariantCoefficients EllipticPairHodge EllipticPairFan EllipticPairCalibration
open EllipticPairStabilization (stable)
open EllipticPairVolumes (Geometry)
open HodgeCohFT (HodgeChernPolynomial)
open EquivariantCalibrationReplay (request)
open BlowupQuantumIdempotents (Index Direction)
open PrimitiveCalibrationEdges SemisimpleCalibration
open PrimitiveElliptic (moving moving_sum)
open StableBridgeLocalization (flag)
open GenusOnePsi (stableArity)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I)
    (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)
    (H : HodgeChernPolynomial C) (L : Geometry U F N P)

include L in
/-- Forgetting an extra marking gives the degree-zero kappa class `2g − 2 + n = 2`. -/
theorem kappa_zero : P.kappa U 1 _ stable 0 = 2 := by
  have base : P.kappa U 1 (Fin 1) stableArity 0 = 1 := by
    simpa only [PsiClasses.kappa, zero_add, pow_one] using L.laws.new
  have eq := L.Q.forget_kappa N P L.K L.hK L.T 1 _ stableArity 0
  rw [base, map_one, pow_zero] at eq
  rw [← P.kappa_rename U 1 _ _ stableArity.option stable (finSuccEquiv 1).symm,
    ← eq_sub_iff_add_eq.mp eq, map_add, map_one, one_add_one_eq_two]

section
variable (z : C.H 1 (Fin 2)) (hz : z ∈ (C.H 1 (Fin 2)).degree 2)
include hz

private theorem positive {k : ℕ} {x : C.H 1 (Fin 2)} (hk : k ≠ 0)
    (hx : x ∈ (C.H 1 (Fin 2)).degree k) : x * z = 0 :=
  C.eq_zero_of_dimension_lt 1 _ stable _ _ (SetLike.mul_mem_graded hx hz)
    (by rw [show StableArity.dimension 1 (Fin 2) = 2 by decide]; omega)

private theorem projector_top (p : Index X) :
    projector X H p stable * z = (request X).euler p • z := by
  have eval (t : Coefficient) : (HodgeCohFT.evaluate H t).value 1 _ stable * z = z := by
    have h := positive z hz one_ne_zero (H.homogeneous 1 _ stable 1)
    change (H.total 1 _ stable).eval _ * z = _
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (H.rank 1 _ stable))]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      H.constant, pow_one, add_mul, one_mul, mul_right_comm _ _ z, h, zero_mul, add_zero]
  rw [projector, EllipticCoverHodge.projector, smul_mul_assoc]
  simp only [HodgeCohFT.tangentTwist, Fin.prod_univ_two, mul_assoc, eval]

private theorem flag_top (i : Fin 2) (w : Coefficientˣ) :
    flag P stable i w * z = (w : Coefficient)⁻¹ • z := by
  rw [flag, Finset.sum_mul, Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr (Nat.succ_pos _)), smul_mul_assoc, pow_zero, one_mul, pow_one,
    Units.val_inv_eq_inv_val]
  intro k _ hk
  have hp : P.psi 1 _ stable i ^ k ∈ (C.H 1 (Fin 2)).degree k := by
    simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded k (P.psi_degree 1 _ stable i)
  rw [smul_mul_assoc, positive z hz hk hp, smul_zero]

include L in
private theorem push_top (w : Coefficientˣ) :
    U.push 1 _ stable (flag P stable.option none w) * z =
      ((w : Coefficient)⁻¹ ^ 2 * 2) • z := by
  rw [UnstableTailLocalization.push_flag, Finset.sum_mul,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by decide)), smul_mul_assoc,
    kappa_zero U F N P L, Units.val_inv_eq_inv_val, mul_smul, two_smul, two_mul]
  intro k _ hk
  rw [smul_mul_assoc, positive z hz hk (P.kappa_degree U 1 _ stable k), smul_zero]

include L in
private theorem wall_top (p : Index X) (x : C.H 1 (Option (Fin 0))) (w : Coefficientˣ)
    (E A A' B B' : Coefficient)
    (ht : ∀ y, attach F P 0 0 y * z = 0) :
    wallSum U F P (projector X H p stable) x w E A A' B B' 0 0 * z =
      (E * (request X).euler p / (w : Coefficient) *
        ((A' - A) * B + (B' - B) * A)) • z := by
  have h00 : (![0,0] : Fin 2 → ℕ) = (fun _ ↦ 0) := by funext i; fin_cases i <;> rfl
  have hold : (fun m : Option (Fin 2) ↦ m.elim 0 (fun _ ↦ (0 : ℕ))) = fun _ ↦ 0 := by
    funext m
    cases m <;> rfl
  simp only [wallSum, add_mul, ht, zero_add, pow_zero, mul_one, h00, EllipticPairForget.retained,
    hold, P.monomial_zero, one_mul, U.projection_formula, smul_mul_assoc, mul_assoc,
    flag_top P z hz, push_top U F N P L z hz, mul_smul_comm, projector_top X H z hz,
    smul_smul, ← add_smul]
  congr 1
  field_simp
  ring

private def variation (d : Direction X) (j l : Index X) (t : Fin 3) : Coefficient :=
  let v := (presentation X).pairs t
  (presentation X).weights d t * v.diff ((request X).restrictions.col j) *
    ((request X).euler v.left * (request X).restrictions v.left l +
     (request X).euler v.right * (request X).restrictions v.right l)

include L in
private theorem sum_on_wall (d : Direction X) (j l : Index X) (t : Fin 3)
    (ht : ∀ y, attach F P 0 0 y * z = 0) :
    ((onWall X d t).map (oriented X U F P H d j l 0 0)).sum * z =
      (variation X d j l t + variation X d l j t) • z := by
  obtain ⟨hl, hr, _⟩ := wall_endpoints X t
  by_cases ha : Active X d t
  · simp only [onWall, if_pos ha, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, add_mul, oriented, wall_top X U F N P H L z hz (ht := ht), Units.val_mk0,
      EllipticPairFan.factors, elliptic, opposite, Bool.false_eq_true, ↓reduceIte, hl, hr,
      variation, FirstOrderFixedPoints.Pair.diff, Matrix.col_apply, ← add_smul]
    congr 1
    field_simp [tangent_ne_zero X t]
    ring
  · simp only [onWall, if_neg ha, List.map_nil, List.sum_nil, zero_mul, variation,
      weight_inactive X d t ha, zero_add, zero_smul]

end

private theorem attach_top (r s : ℕ) (hrs : r + s = 2) (x : C.H 1 (Option (Fin 0))) :
    attach F P 0 0 x * P.monomial 1 _ stable ![r, s] = 0 := by
  simp only [PsiClasses.monomial, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases r with
  | zero =>
    rw [show s = 2 by omega, pow_zero, one_mul, pow_two, ← mul_assoc, attach_mul_psi, zero_mul]
  | succ r =>
    rw [pow_succ', ← mul_assoc, ← mul_assoc, attach_mul_psi, zero_mul, zero_mul]

variable (d : Direction X) (j l : Index X) (r s : ℕ) (hrs : r + s = 2)
include L hrs

/-- At total cotangent degree two only the variation of the fixed-point basis remains.
This identity holds in cohomology before integration. -/
theorem classValue_mul_top :
    classValue X U F P H d j l 0 0 * P.monomial 1 _ stable ![r, s] =
      ((∑ i, moving X d ((request X).restrictions.col j) i * (request X).restrictions i l) +
       (∑ i, moving X d ((request X).restrictions.col l) i * (request X).restrictions i j)) •
        P.monomial 1 _ stable ![r, s] := by
  have hz := P.monomial_degree 1 _ stable ![r, s]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hrs] at hz
  have hmov (i k : Index X) :
      ∑ p, moving X d ((request X).restrictions.col i) p * (request X).restrictions p k =
        ∑ t, variation X d i k t :=
    moving_sum X d ((request X).restrictions.col i) ((request X).restrictions.col k)
  rw [regroup, hmov, hmov, ← Finset.sum_add_distrib, Fin.sum_univ_three]
  simp only [orientations, List.map_append, List.sum_append, add_mul,
    sum_on_wall X U F N P H L _ hz (ht := attach_top F P r s hrs), add_smul]

/-- Each of the three top cotangent tests gives the primitive variation of the
fixed-point trace divided by 24, with the two ordered inputs differentiated in turn. -/
theorem integral :
    I.integrate 1 _ stable (classValue X U F P H d j l 0 0 * P.monomial 1 _ stable ![r, s]) =
      ((∑ i, moving X d ((request X).restrictions.col j) i * (request X).restrictions i l) +
       (∑ i, moving X d ((request X).restrictions.col l) i * (request X).restrictions i j)) /
        24 := by
  have hv := EllipticPairVolumes.integral U F N P L stable ![r, s] 0 (by decide)
  simp only [pow_zero, mul_one, EllipticPairVolumes.moment, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, hrs, Fintype.card_fin, add_zero,
    Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, false_and, ↓reduceIte, Nat.cast_one] at hv
  rw [classValue_mul_top X U F N P H L d j l r s hrs, map_smul, hv,
    smul_eq_mul, ← mul_div_assoc, mul_one]

end AxiomaticGW.GKM.EllipticPairPrimaryTop
