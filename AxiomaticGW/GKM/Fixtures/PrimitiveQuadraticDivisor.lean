/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairClassicalComparison
public import AxiomaticGW.GKM.Fixtures.EllipticPairFrame
public import AxiomaticGW.GKM.Fixtures.EllipticPairLinearTrace
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticDivisorWeights

/-! # Single cotangent tests of the primitive quadratic packet

A single labelled cotangent leaves the divisor coefficients of the graph.
Its pairing with κ₁ gives one copy of the translation for each leg.
The rational tail vanishes, and the ordered loop pairs to one.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open GiventalEllipticTwoFrame TautologicalStratum
open BlowupQuantumIdempotents (Index)
open EllipticPairHodge (packetClass)
open PairDivisor (weight inputs)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} {U : ForgetfulPushforward C I}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    {P : PsiClasses C} (L : EllipticPairVolumes.Geometry U F N P)
    (Z : StrataRealization C 1 (Fin 2))
    (R : EllipticPairClassicalComparison.Realization U F N P Z)
    (d : Fin (count X)) (j l : Index X)

private theorem divisor_sum :
    weight X d j l (kappaGenerator 1 _ stable 1) * (2 / 24) +
      (weight X d j l (psi 0) * (1 / 24) + weight X d j l (psi 1) * (1 / 24)) +
      weight X d j l irreducible =
    EllipticPairLinearTrace.value X (direction X d)
      ((request X).restrictions.col j) ((request X).restrictions.col l) := by
  have h := congrArg₂ (· + ·) (PairDivisor.translation_leg X d j l 0)
    (PairDivisor.translation_leg X d j l 1)
  simp only [sub_zero, sub_self, cons_val_zero, cons_val_one, ← Finset.sum_add_distrib,
    ← mul_add] at h
  rw [PairDivisor.ordered_loop, EllipticPairLinearTrace.value]
  simp only [col_apply]
  rw [← h]
  ring

include L R in
/-- The two original labels give the same integral against the elementary
cotangent test, with the primitive coefficient extracted in the moving frame. -/
theorem packet_pair_divisor (s : Fin 2) :
    I.integrate 1 _ stable (packetClass X (frame X) (certified_two X) Z
      (curve X d) (curve_mem X d) ![Pi.single j 1, Pi.single l 1] * P.psi 1 _ stable s) =
    EllipticPairLinearTrace.value X (direction X d)
      ((request X).restrictions.col j) ((request X).restrictions.col l) := by
  let test := (I.integrate 1 _ stable).comp (LinearMap.mulRight Coefficient (P.psi 1 _ stable s))
  have cut (n : ℕ) (hn : 1 < n) (x : C.H 1 (Fin 2)) (hx : x ∈ (C.H 1 (Fin 2)).degree n) :
      test x = 0 := by
    exact I.integrate_of_degree_ne 1 _ stable (n + 1) _
      (SetLike.mul_mem_graded hx (P.psi_degree 1 _ stable s))
      (by rw [show StableArity.dimension 1 (Fin 2) = 2 by decide]; omega)
  have hz : test (Z.map (StrataModule.basis (fundamental 1 _ stable))) = 0 := by
    apply I.integrate_of_degree_ne 1 _ stable _ _
      (SetLike.mul_mem_graded (Z.map_basis_degree _) (P.psi_degree 1 _ stable s))
    rw [fundamental_codimension]
    decide
  have ha : (fun t i ↦ NovikovSeries.C X.effective
      ((![Pi.single j 1, Pi.single l 1] : Fin 2 → Index X → Coefficient) t i)) =
      inputs X j l := by
    funext t i
    have ht : (![Pi.single j 1, Pi.single l 1] : Fin 2 → Index X → Coefficient) t =
        Pi.single (![j, l] t) 1 := by fin_cases t <;> rfl
    simp only [ht, inputs, Pi.single_apply, apply_ite (NovikovSeries.C X.effective),
      map_one, map_zero]
  letI : Algebra ℚ (GiventalNovikovEdge.Coefficients X.effective Coefficient (bound X)) :=
    GiventalNovikovEdge.rationalAlgebra X.effective Coefficient (bound X)
  change test (packetClass X _ _ _ _ _ _) = _
  rw [packetClass, ha, GiventalNovikovFrame.Certified.surfaceClass,
    GiventalNovikovGraphAction.graphClass,
    GiventalBoundaryPrecision.map_sum_at _ (by decide : 1 ≤ 2) _ Z _ test cut,
    show Classical.decEq (Fin 2) = (inferInstance : DecidableEq (Fin 2))
        from Subsingleton.elim _ _]
  change ∑ x ∈ boundedStrata (Fin 2) 1 1, weight X d j l x • test (Z.map (StrataModule.basis x)) = _
  rw [sum_frame, hz, smul_zero, zero_add]
  simp only [test, LinearMap.comp_apply, LinearMap.mulRight_apply, R.kappa, R.cotangent,
    R.loop, R.separating, EllipticPairDivisorGeometry.kappa_mul_psi U F N P L,
    EllipticPairClassicalComparison.pair L, EllipticPairClassicalComparison.ordered_loop L,
    EllipticPairDivisorGeometry.tail_mul_psi F P, smul_eq_mul, mul_zero, add_zero, mul_one]
  exact divisor_sum X d j l

end AxiomaticGW.GKM.PrimitiveNovikovWindow
