/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairClassicalComparison
public import AxiomaticGW.GKM.Fixtures.EllipticPairFrame
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticTailWeights

/-! # The rational-tail part of the primitive two-marked packet

For a linear test annihilating the unit, Hodge line and top degree,
the raw ordered loop vanishes. The two old cotangents, first kappa class
and separating divisor have the same image. Their coefficients combine
into the product of the two restriction differences along each wall.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow

open EquivariantCoefficients EquivariantCalibrationReplay
open GiventalEllipticTwoFrame TautologicalStratum
open BlowupQuantumIdempotents (Index)
open EllipticPairHodge (packetClass attach)
open EllipticPairVolumes (ellipticBoundary)
open PairDivisor (weight inputs)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} {U : ForgetfulPushforward C I}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I} {P : PsiClasses C}
    (Z : StrataRealization C 1 (Fin 2))
    (R : EllipticPairClassicalComparison.Realization U F N P Z)
    (d : Fin (count X)) (j l : Index X)

include R in
/-- The first positive coefficient of the quadratic packet against a test
selecting the separating divisor modulo the Hodge line. -/
theorem packet_pair_tail {M : Type*} [AddCommGroup M] [Module Coefficient M]
    (T : C.H 1 (Fin 2) →ₗ[Coefficient] M) (x : M)
    (h₁ : T 1 = 0) (hl : T (ellipticBoundary N stable) = 0)
    (h₂ : ∀ z ∈ (C.H 1 (Fin 2)).degree 2, T z = 0)
    (hψ : ∀ i, T (P.psi 1 _ stable i) = x)
    (hκ : T (P.kappa U 1 _ stable 1) = x)
    (hδ : T (attach F P 0 0 1) = x) :
    T (packetClass X (frame X) (certified_two X) Z
      (curve X d) (curve_mem X d) ![Pi.single j 1, Pi.single l 1]) =
    EllipticPairTailTrace.value X (direction X d)
      ((request X).restrictions.col j) ((request X).restrictions.col l) • x := by
  have cut (n : ℕ) (hn : 1 < n) (z : C.H 1 (Fin 2)) (hz : z ∈ (C.H 1 (Fin 2)).degree n) :
      T z = 0 := by
    rcases eq_or_lt_of_le (show 2 ≤ n from hn) with rfl | h
    · exact h₂ z hz
    · rw [C.eq_zero_of_dimension_lt 1 _ stable n z hz h, map_zero]
  have loop : T (N.push 0 _ stable 1) = 0 := by
    rw [ellipticBoundary, map_smul] at hl
    exact (smul_eq_zero.mp hl).resolve_left (by norm_num)
  have tail : T (Z.map (StrataModule.basis tail)) = x := by
    rw [R.separating]
    simp only [attach, EllipticPairStabilization.rationalTail_eq, and_self, if_true] at hδ
    exact hδ
  have lift : (fun t i ↦ NovikovSeries.C X.effective
      ((![Pi.single j 1, Pi.single l 1] : Fin 2 → Index X → Coefficient) t i)) =
      inputs X j l := by
    funext t i
    have ht : (![Pi.single j 1, Pi.single l 1] : Fin 2 → Index X → Coefficient) t =
        Pi.single (![j, l] t) 1 := by fin_cases t <;> rfl
    simp only [ht, inputs, Pi.single_apply, apply_ite (NovikovSeries.C X.effective),
      map_one, map_zero]
  letI : Algebra ℚ (GiventalNovikovEdge.Coefficients X.effective Coefficient (bound X)) :=
    GiventalNovikovEdge.rationalAlgebra X.effective Coefficient (bound X)
  rw [packetClass, lift, GiventalNovikovFrame.Certified.surfaceClass,
    GiventalNovikovGraphAction.graphClass,
    GiventalBoundaryPrecision.map_sum_at _ (by decide : 1 ≤ 2) _ Z _ T cut,
    show Classical.decEq (Fin 2) = (inferInstance : DecidableEq (Fin 2))
        from Subsingleton.elim _ _]
  change ∑ z ∈ boundedStrata (Fin 2) 1 1, weight X d j l z • T (Z.map (StrataModule.basis z)) = _
  rw [sum_frame, ← PairDivisor.tail_sum]
  simp only [R.fundamental, R.kappa, R.cotangent, R.loop, h₁, hκ, hψ, loop, tail,
    smul_zero, zero_add, add_zero, add_smul, add_assoc]

end AxiomaticGW.GKM.PrimitiveNovikovWindow
