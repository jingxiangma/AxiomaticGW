/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EquivariantCalibrationReplay
public import AxiomaticGW.GKM.Fixtures.CurveReplay
public import AxiomaticGW.Tautological.EllipticDivisors

/-! # The classical linear diagonal on the one-marked elliptic curve

The unit translation, inverse-loop leg and raw self-gluing are the three
codimension-one graphs. The symmetry factor on the self-gluing is one half.
The surface tangent Hodge factor determines the classical linear diagonal in
the original, unnormalized fixed-point basis.
-/

@[expose] public section
namespace AxiomaticGW.GKM.EllipticClassicalDiagonal
open EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Index)
open GenusOnePsi (stableArity)
open CurveConventionCertificate (character)
noncomputable section

variable (X : SurfaceTarget)

/-- Both tangent characters in the original ordered toric fan frame. -/
def tangent : (Y : SurfaceTarget) → Index Y → Fin 2 → Coefficient
  | .plane, i, j => character (CurveFrames.Plane.request.tangent i j)
  | .hirzebruchOne, i, j => character (CurveFrames.OneBlowup.request.tangent i j)
  | .blowupTwo, i, j => character (CurveFrames.TwoBlowups.request.tangent i j)

/-- The Chern restriction and the metric's Euler factor use this same pair of weights. -/
theorem tangent_frame (i : Index X) :
    (request X).tangentSum i = tangent X i 0 + tangent X i 1 ∧
    (request X).euler i = tangent X i 0 * tangent X i 1 := by
  cases X
  · exact ⟨CurveReplay.Plane.accepted.state_tangentSum i, CurveReplay.Plane.accepted.state_euler i⟩
  · exact ⟨CurveReplay.OneBlowup.accepted.state_tangentSum i,
      CurveReplay.OneBlowup.accepted.state_euler i⟩
  · exact ⟨CurveReplay.TwoBlowups.accepted.state_tangentSum i,
      CurveReplay.TwoBlowups.accepted.state_euler i⟩

/-- Each actual fixed-point tangent is invertible in the torus fraction field. -/
theorem tangent_ne_zero (i : Index X) (j : Fin 2) : tangent X i j ≠ 0 := by
  have he := (accepted X).euler_ne_zero i
  rw [(accepted X).euler_eq, (tangent_frame X i).2] at he
  fin_cases j
  · exact left_ne_zero_of_mul he
  · exact right_ne_zero_of_mul he

/-- First Taylor coefficient in the tangent-character convention of the GKM producer. -/
def diagonal (i : Index X) : Coefficient :=
  -((request X).tangentSum i / (request X).euler i) / 12

/-- The constant flag coefficient for an arbitrary diagonal linear loop. -/
def edge (b : Index X → Coefficient) (i : Index X) : Coefficient :=
  b i * (request X).euler i

/-- The part of the inverse-metric numerator linear in the two cotangent variables.
Division by their sum gives the constant flag coefficient. -/
theorem edge_numerator (b : Index X → Coefficient) (i : Index X) (z w : Coefficient) :
    z * b i * (request X).euler i + (request X).euler i * (w * b i) =
      (z + w) * edge X b i := by
  unfold edge
  ring

/-- Contract the genus-zero vertex and the two node flags with the graph automorphism. -/
def loopWeight (b a : Index X → Coefficient) : Coefficient :=
  (∑ i, ((request X).euler i)⁻¹ * a i * edge X b i) /
    (GenusOnePsi.loopExpression.graph.automorphismCount : Coefficient)

theorem loopWeight_eq (b a : Index X → Coefficient) :
    loopWeight X b a = (∑ i, a i * b i) / 2 := by
  rw [loopWeight, GenusOnePsi.loop_automorphisms]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have he := (accepted X).euler_ne_zero i
  rw [(accepted X).euler_eq] at he
  unfold edge
  field_simp

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)

/-- The class with the degree-zero TFT term and the three first-order graph contributions. -/
def classValue (b a : Index X → Coefficient) : C.H 1 (Fin 1) :=
  (∑ i, a i) • 1 + (∑ i, a i * b i) • P.kappa U 1 (Fin 1) stableArity 1 -
    (∑ i, a i * b i) • P.psi 1 (Fin 1) stableArity 0 +
    loopWeight X b a • N.push 0 (Fin 1) stableArity 1

/-- The elliptic cotangent line and the translation cancel. The raw loop contributes
twelve times the diagonal coefficient to the normalized Hodge class. -/
theorem classValue_loop (b a : Index X → Coefficient) (hodge : C.H 1 (Fin 1))
    (hk : P.kappa U 1 (Fin 1) stableArity 1 = P.psi 1 (Fin 1) stableArity 0)
    (hh : hodge = (1 / 24 : Coefficient) • N.push 0 (Fin 1) stableArity 1) :
    classValue X U N P b a = (∑ i, a i) • 1 + (12 * ∑ i, a i * b i) • hodge := by
  rw [classValue, hk, add_sub_cancel_right, loopWeight_eq, hh, smul_smul]
  congr 2
  ring

/-- At degree zero the complete one-marking graph class agrees with the surface tangent
Hodge correction in every state, over the full two-character field. -/
theorem classValue_diagonal (a : Index X → Coefficient) (hodge : C.H 1 (Fin 1))
    (hk : P.kappa U 1 (Fin 1) stableArity 1 = P.psi 1 (Fin 1) stableArity 0)
    (hh : hodge = (1 / 24 : Coefficient) • N.push 0 (Fin 1) stableArity 1) :
    classValue X U N P (diagonal X) a = (∑ i, a i) • 1 -
      (∑ i, a i * ((request X).tangentSum i / (request X).euler i)) • hodge := by
  rw [classValue_loop X U N P _ _ hodge hk hh]
  have hw : 12 * (∑ i, a i * diagonal X i) =
      -(∑ i, a i * ((request X).tangentSum i / (request X).euler i)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold diagonal
    ring
  rw [hw, neg_smul, sub_eq_add_neg]

/-- In a single projector the source's two ordered tangent Hodge polynomials reduce
to the class used above. The square vanishes already on the one-marked space. -/
theorem hodge_factors (w v : Coefficient) (hw : w ≠ 0) (hv : v ≠ 0)
    (hodge : C.H 1 (Fin 1)) (hg : hodge ∈ (C.H 1 (Fin 1)).degree 1) :
    (1 - w⁻¹ • hodge) * (1 - v⁻¹ • hodge) =
      1 - ((w + v) / (w * v)) • hodge := by
  have hz : hodge ^ 2 = 0 := C.eq_zero_of_dimension_lt 1 _ stableArity 2 _
    (by simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded 2 hg) (by decide)
  have hcross : (w⁻¹ • hodge) * (v⁻¹ • hodge) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← pow_two, hz, smul_zero, smul_zero]
  have hsum : (w + v) / (w * v) = w⁻¹ + v⁻¹ := by
    field_simp
    exact add_comm _ _
  rw [sub_mul, one_mul, mul_sub, mul_one, hcross, sub_zero, hsum, add_smul]
  abel

/-- Direct comparison to both ordered tangent Hodge factors at each fixed point.
The result holds in cohomology for every state in the localized surface algebra. -/
theorem classValue_eq_tangent_factors (a : Index X → Coefficient)
    (hk : P.kappa U 1 (Fin 1) stableArity 1 = P.psi 1 (Fin 1) stableArity 0)
    (hp : P.psi 1 (Fin 1) stableArity 0 =
      (1 / 24 : Coefficient) • N.push 0 (Fin 1) stableArity 1) :
    classValue X U N P (diagonal X) a =
      ∑ i, a i • ((1 - (tangent X i 0)⁻¹ • P.psi 1 (Fin 1) stableArity 0) *
        (1 - (tangent X i 1)⁻¹ • P.psi 1 (Fin 1) stableArity 0)) := by
  rw [classValue_diagonal X U N P _ _ hk hp]
  simp only [hodge_factors _ _ (tangent_ne_zero X _ _) (tangent_ne_zero X _ _)
      _ (P.psi_degree _ _ _ _), ← (tangent_frame X _).1, ← (tangent_frame X _).2,
    smul_sub, smul_smul, Finset.sum_sub_distrib, Finset.sum_smul]

attribute [local instance] strataRealizationModule

/-- Starting from the two original admcycles row vanishings, the full classical graph
class equals the localized elliptic tangent Hodge product, with the marked cotangent
line as the one-marked Hodge representative. -/
theorem classValue_of_admcycles (a : Index X → Coefficient)
    (A : ∀ g S, [Fintype S] → StrataRealization C g S) (F : SeparatingPushforward C I)
    (hbase : (A 1 (Fin 1)).LegPsiCompatible P stableArity)
    (hfund : (A 1 (Fin 1)).map (StrataModule.basis
      (TautologicalStratum.fundamental 1 (Fin 1) stableArity)) = 1)
    (hnew : (A 1 (Option (Fin 1))).LegPsiCompatible P stableArity.option)
    (hvol : (A 1 (Option (Fin 1))).map (StrataModule.basis
      (TautologicalStratum.fundamental 1 (Option (Fin 1)) stableArity.option)) = 1)
    (hk : (A 1 (Fin 1)).KappaForgetfulCompatible (A 1 (Option (Fin 1))) U stableArity 1)
    (hn : GenusOnePsi.loopExpression.Compatible A F N)
    (hrows : ∀ i, (A 1 (Fin 1)).map
      (RelationCertificate.interpret GenusOnePsi.columns (GenusOnePsi.rows i)) = 0) :
    classValue X U N P (diagonal X) a =
      ∑ i, a i • ((1 - (tangent X i 0)⁻¹ • P.psi 1 (Fin 1) stableArity 0) *
        (1 - (tangent X i 1)⁻¹ • P.psi 1 (Fin 1) stableArity 0)) := by
  obtain ⟨hk', hp⟩ := GenusOnePsi.realized_divisors A U F N P hbase hfund hnew hvol hk hn hrows
  apply classValue_eq_tangent_factors X U N P a hk'
  change P.psi 1 (Fin 1) stableArity 0 = (algebraMap ℚ Coefficient (1 / 24)) •
    N.push 0 (Fin 1) stableArity 1 at hp
  simpa only [map_div₀, map_one, map_ofNat] using hp

/-- The normalized loop fixes every diagonal coefficient by testing its own projector. -/
theorem diagonal_unique (b : Index X → Coefficient)
    (h : ∀ a : Index X → Coefficient, 12 * (∑ i, a i * b i) =
      -(∑ i, a i * ((request X).tangentSum i / (request X).euler i))) :
    b = diagonal X := by
  funext i
  have hi := h (Pi.single i 1)
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at hi
  unfold diagonal
  linear_combination hi / 12

/-- Integration of the full graph class with the genus-zero three-point volume fixed
to one. The degree-zero TFT and positive-codimension loop have separate degrees. -/
theorem integrate_classValue (b a : Index X → Coefficient)
    (hk : P.kappa U 1 (Fin 1) stableArity 1 = P.psi 1 (Fin 1) stableArity 0)
    (vol : I.integrate 0 (Option (Option (Fin 1)))
      (StableArity.double_option_iff.mpr stableArity) 1 = 1) :
    I.integrate 1 (Fin 1) stableArity (classValue X U N P b a) =
      (∑ i, a i * b i) / 2 := by
  have hzero := I.integrate_of_degree_ne 1 (Fin 1) stableArity 0 1
    SetLike.GradedOne.one_mem (by decide)
  rw [classValue, hk, add_sub_cancel_right, map_add, map_smul, map_smul, hzero,
    smul_zero, zero_add, N.integrate_push, vol, smul_eq_mul, mul_one, loopWeight_eq]

/-- Multiplication by the marked cotangent line kills the entire divisor correction
by dimension, leaving the genus-one TFT trace divided by 24. -/
theorem integrate_psi_classValue (b a : Index X → Coefficient)
    (hk : P.kappa U 1 (Fin 1) stableArity 1 = P.psi 1 (Fin 1) stableArity 0)
    (hp : P.psi 1 (Fin 1) stableArity 0 =
      (1 / 24 : Coefficient) • N.push 0 (Fin 1) stableArity 1)
    (vol : I.integrate 0 (Option (Option (Fin 1)))
      (StableArity.double_option_iff.mpr stableArity) 1 = 1) :
    I.integrate 1 (Fin 1) stableArity
      (P.psi 1 (Fin 1) stableArity 0 * classValue X U N P b a) = (∑ i, a i) / 24 := by
  have hz : P.psi 1 (Fin 1) stableArity 0 * N.push 0 (Fin 1) stableArity 1 = 0 :=
    C.eq_zero_of_dimension_lt 1 _ stableArity 2 _
      (SetLike.mul_mem_graded (P.psi_degree _ _ _ _)
        (N.push_degree 0 _ _ 0 1 SetLike.GradedOne.one_mem)) (by decide)
  rw [classValue, hk, add_sub_cancel_right, mul_add, mul_smul_comm, mul_one,
    mul_smul_comm, hz, smul_zero, add_zero, hp, map_smul, map_smul, N.integrate_push, vol]
  simp only [smul_eq_mul, mul_one, div_eq_mul_inv, one_mul]

/-- Agreement of the primary graph degrees on the original toric cohomology basis
already determines the entire diagonal. The inverse restriction table supplies the
passage to individual fixed-point projectors. -/
theorem unique_of_basis_degrees (b c : Index X → Coefficient)
    (hk : P.kappa U 1 (Fin 1) stableArity 1 = P.psi 1 (Fin 1) stableArity 0)
    (vol : I.integrate 0 (Option (Option (Fin 1)))
      (StableArity.double_option_iff.mpr stableArity) 1 = 1)
    (hs : ∀ j, I.integrate 1 (Fin 1) stableArity
        (classValue X U N P b ((request X).restrictions.col j)) =
      I.integrate 1 (Fin 1) stableArity
        (classValue X U N P c ((request X).restrictions.col j))) : b = c := by
  classical
  have hr : Matrix.vecMul b (request X).restrictions =
      Matrix.vecMul c (request X).restrictions := by
    funext j
    have h := hs j
    rw [integrate_classValue X U N P _ _ hk vol, integrate_classValue X U N P _ _ hk vol,
      div_left_inj' (by norm_num : (2 : Coefficient) ≠ 0)] at h
    simpa only [Matrix.vecMul, dotProduct, Matrix.col_apply, mul_comm] using h
  have hinv := (accepted X).restrictions_inverse
  rw [(accepted X).restrictions_eq] at hinv
  have he := congrArg (fun w ↦ Matrix.vecMul w (tables X).inverse) hr
  simpa only [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one] using he

end
end AxiomaticGW.GKM.EllipticClassicalDiagonal
