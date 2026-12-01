/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.CharacterDegree
public import AxiomaticGW.GKM.Fixtures.EquivariantCalibrationReplay
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Equivariant degrees of the exchanged toric state spaces

The fixed restrictions are homogeneous in each basis column. Cramer's
rule gives the opposite degree in the corresponding row of their inverse.
The localization formulas then grade the entire metric, inverse metric and
classical cup-product tables in the two-character fraction field.
-/

@[expose] public section
namespace AxiomaticGW.GKM.SurfaceCharacterDegrees
open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open SmallQuantumGeneratorComparison (state)
open BlowupQuantumIdempotents (Index)
noncomputable section

variable (X : SurfaceTarget)

/-- Ordinary complex codimension of the original toric basis state. -/
def weight (j : Index X) : ℤ := (state X j).codimension

private theorem degree_one : CharacterDegree 0 (1 : Coefficient) := by
  simpa only [Rat.cast_one] using CharacterDegree.rational 1

private theorem point_lift : CharacterDegree 2 (y^2 - x*y) := by
  rw [pow_two]
  exact (CharacterDegree.second.mul CharacterDegree.second).sub
    (CharacterDegree.first.mul CharacterDegree.second)

theorem restrictions (i j : Index X) :
    CharacterDegree (weight X j) ((request X).restrictions i j) := by
  cases X <;> fin_cases i <;> fin_cases j <;> first
    | exact CharacterDegree.zero _
    | exact degree_one
    | exact CharacterDegree.first
    | exact CharacterDegree.second
    | exact CharacterDegree.first.neg
    | exact CharacterDegree.second.neg
    | exact CharacterDegree.first.sub CharacterDegree.second
    | exact CharacterDegree.second.sub CharacterDegree.first
    | exact point_lift

theorem euler (i : Index X) : CharacterDegree 2 ((request X).euler i) := by
  have hx := CharacterDegree.first
  have hy := CharacterDegree.second
  cases X <;> fin_cases i <;> first
    | exact hx.mul hy
    | exact (hx.sub hy).mul hy.neg
    | exact (hx.sub hy).mul hy
    | exact hx.neg.mul (hy.sub hx)
    | exact hx.mul (hy.sub hx)
    | exact hx.neg.mul hy
    | exact hy.neg.mul (hy.sub hx)

private theorem det_degree {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J Coefficient) (w : J → ℤ) (hA : ∀ i j, CharacterDegree (w j) (A i j)) :
    CharacterDegree (∑ j, w j) A.det := by
  rw [det_apply]
  apply CharacterDegree.sum
  intro σ _
  have h := CharacterDegree.prod Finset.univ (w := w) (fun i _ ↦ hA (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he
  · simpa only [he, one_smul] using h
  · simpa only [he, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul] using h.neg

/-- Row i of the certified inverse restriction matrix has degree minus the ith
basis codimension. Cramer's rule avoids choosing or specializing torus weights. -/
theorem inverse (i j : Index X) : CharacterDegree (-weight X i) ((tables X).inverse i j) := by
  let A := (request X).restrictions
  let B := (tables X).inverse
  have hinv : B * A = 1 := by simpa only [A, B, ← (accepted X).restrictions_eq] using
    (accepted X).inverse_restrictions
  have hn : A.det ≠ 0 := by
    have hd := congrArg Matrix.det hinv
    rw [det_mul, det_one] at hd
    exact right_ne_zero_of_mul (hd ▸ one_ne_zero)
  let v : Index X → Coefficient := Pi.single j 1
  let w (k : Index X) := if k = i then 0 else weight X k
  have hw : (∑ k, w k) = (∑ k, weight X k) - weight X i := by
    have he (k : Index X) : w k = weight X k - (if k = i then weight X i else 0) := by
      by_cases h : k = i
      · simp only [h, w, ↓reduceIte, sub_self]
      · simp only [w, if_neg h, sub_zero]
    simp only [he, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hA (k l : Index X) : CharacterDegree (w l) (A.updateCol i v k l) := by
    rw [updateCol_apply]
    by_cases hl : l = i
    · subst l
      simp only [w, ↓reduceIte, v, Pi.single_apply]
      split
      · exact degree_one
      · exact CharacterDegree.zero _
    · simp only [w, if_neg hl]
      exact restrictions X k l
  have hc := det_degree (A.updateCol i v) w hA
  rw [hw, ← cramer_apply] at hc
  have hd := det_degree A (weight X) (restrictions X)
  have hh := congrArg (fun z ↦ B *ᵥ z) (mulVec_cramer A v)
  rw [mulVec_mulVec, hinv, one_mulVec, mulVec_smul, mulVec_single_one] at hh
  have hi := congrFun hh i
  change A.cramer v i = A.det * B i j at hi
  have hb : B i j = A.cramer v i / A.det := (eq_div_iff hn).mpr (by rw [hi, mul_comm])
  change CharacterDegree _ (B i j)
  rw [hb]
  simpa only [sub_right_comm (∑ k, weight X k) (weight X i) (∑ k, weight X k),
    sub_self, zero_sub] using hc.div hd

/-- Pairing degrees include the complex dimension two of the target. -/
theorem metric (i j : Index X) :
    CharacterDegree (weight X i + weight X j - 2) ((tables X).metric i j) := by
  have h := accepted X
  rw [h.metric_eq, h.restrictions_eq, h.euler_eq, Matrix.mul_apply]
  apply CharacterDegree.sum
  intro k _
  rw [mul_diagonal, transpose_apply]
  convert ((restrictions X k i).mul (euler X k).inv).mul (restrictions X k j) using 1
  omega

theorem inverse_metric (i j : Index X) :
    CharacterDegree (2 - weight X i - weight X j) ((tables X).inverseMetric i j) := by
  have h := accepted X
  rw [h.inverseMetric_eq, h.euler_eq, Matrix.mul_apply]
  apply CharacterDegree.sum
  intro k _
  rw [mul_diagonal, transpose_apply]
  convert ((inverse X i k).mul (euler X k)).mul (inverse X j k) using 1
  omega

theorem product (i j k : Index X) :
    CharacterDegree (weight X i + weight X j - weight X k) ((tables X).products i j k) := by
  have h := accepted X
  have hh := congrArg (fun v ↦ (tables X).inverse *ᵥ v) (h.products_eq i j)
  rw [mulVec_mulVec, h.inverse_restrictions, one_mulVec, h.restrictions_eq] at hh
  rw [hh, mulVec_apply_eq_sum]
  apply CharacterDegree.sum
  intro l _
  change CharacterDegree _ (_ * ((request X).restrictions l i * (request X).restrictions l j))
  convert (inverse X k l).mul ((restrictions X l i).mul (restrictions X l j)) using 1
  omega

end
end AxiomaticGW.GKM.SurfaceCharacterDegrees
