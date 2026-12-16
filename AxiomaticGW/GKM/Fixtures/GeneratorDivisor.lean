/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairClassicalComparison
public import AxiomaticGW.GKM.Fixtures.GeneratorDivisorWeights

/-! # Divisor and rational-tail tests at any retained generator

These tests depend only on the projected two-marked action through codimension
one. In particular the same formulas apply when the energy bound also contains
a decomposable class of the same energy as the chosen generator.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GeneratorProjection

open EllipticPairVolumes (ellipticBoundary)
open EllipticPairHodge (attach)
open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open GiventalEllipticTwoFrame TautologicalStratum
open SmallQuantumGeneratorComparison (generator)
open BlowupQuantumIdempotents (Index Direction)

variable (X : SurfaceTarget) (d : Direction X) {E : ℕ}
    (hb : generator X d ∈ X.effective.bounded E)
    {g h u : Index X → NovikovSeries X.effective Coefficient}
    {P Q η : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (f : GiventalNovikovFrame.Certified X.effective E g P Q η u)
    (jet : GiventalNovikovJet.Certified X.effective E 2 g h R T)
    (native : Native X d g h P R)
    {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {ψ : PsiClasses C}
    (L : EllipticPairVolumes.Geometry U F N ψ)
    (Z : StrataRealization C 1 (Fin 2))
    (D : EllipticPairClassicalComparison.Realization U F N ψ Z)
    (j l : Index X)

private theorem map_packet {M : Type*} [AddCommMonoid M] [Module Coefficient M]
    (test : C.H 1 (Fin 2) →ₗ[Coefficient] M)
    (cut : ∀ n > 1, ∀ z ∈ (C.H 1 (Fin 2)).degree n, test z = 0) :
    test (EllipticPairHodge.packetClass X f jet Z (generator X d) hb
      ![Pi.single j 1, Pi.single l 1]) =
    ∑ x ∈ boundedStrata (Fin 2) 1 1,
      PairDivisor.weight X d hb (P := P) jet j l x • test (Z.map (StrataModule.basis x)) := by
  letI : Algebra ℚ (DualNumber Coefficient) := dualAlgebra Coefficient
  rw [packetClass X d hb f jet Z j l,
    GiventalBoundaryPrecision.map_sum_at _ (by decide : 1 ≤ 2) _ Z _ test cut,
    show Classical.decEq (Fin 2) = (inferInstance : DecidableEq (Fin 2))
      from Subsingleton.elim _ _]
  rfl

include native D

include L in
/-- Either cotangent tests the same primitive coefficient of the two-marked
quadratic packet. The ordered loop acts on both moving insertions. -/
theorem packet_pair_divisor (s : Fin 2) :
    I.integrate 1 _ stable (EllipticPairHodge.packetClass X f jet Z (generator X d) hb
      ![Pi.single j 1, Pi.single l 1] * ψ.psi 1 _ stable s) =
    EllipticPairLinearTrace.value X d
      ((request X).restrictions.col j) ((request X).restrictions.col l) := by
  let test := (I.integrate 1 _ stable).comp (LinearMap.mulRight Coefficient (ψ.psi 1 _ stable s))
  have cut (n : ℕ) (hn : 1 < n) (z : C.H 1 (Fin 2)) (hz : z ∈ (C.H 1 (Fin 2)).degree n) :
      test z = 0 := by
    exact I.integrate_of_degree_ne 1 _ stable (n + 1) _
      (SetLike.mul_mem_graded hz (ψ.psi_degree 1 _ stable s))
      (by rw [show StableArity.dimension 1 (Fin 2) = 2 by decide]; omega)
  have hz : test (Z.map (StrataModule.basis (fundamental 1 _ stable))) = 0 := by
    apply I.integrate_of_degree_ne 1 _ stable _ _
      (SetLike.mul_mem_graded (Z.map_basis_degree _) (ψ.psi_degree 1 _ stable s))
    rw [fundamental_codimension]
    decide
  change test (EllipticPairHodge.packetClass X _ _ _ _ _ _) = _
  rw [map_packet X d hb f jet Z j l test cut, sum_frame, hz, smul_zero, zero_add]
  simp only [test, LinearMap.comp_apply, LinearMap.mulRight_apply, D.kappa, D.cotangent,
    D.loop, D.separating, EllipticPairDivisorGeometry.kappa_mul_psi U F N ψ L,
    EllipticPairClassicalComparison.pair L, EllipticPairClassicalComparison.ordered_loop L,
    EllipticPairDivisorGeometry.tail_mul_psi F ψ, smul_eq_mul, mul_zero, add_zero, mul_one]
  exact PairDivisor.divisor_sum X d hb jet native j l

/-- A test killing the unit, the Hodge line and top classes sees only the
separating divisor, with the product of the two restriction differences. -/
theorem packet_pair_tail {M : Type*} [AddCommGroup M] [Module Coefficient M]
    (test : C.H 1 (Fin 2) →ₗ[Coefficient] M) (x : M)
    (h₁ : test 1 = 0) (hl : test (ellipticBoundary N stable) = 0)
    (h₂ : ∀ z ∈ (C.H 1 (Fin 2)).degree 2, test z = 0)
    (hψ : ∀ i, test (ψ.psi 1 _ stable i) = x)
    (hκ : test (ψ.kappa U 1 _ stable 1) = x)
    (hδ : test (attach F ψ 0 0 1) = x) :
    test (EllipticPairHodge.packetClass X f jet Z (generator X d) hb
      ![Pi.single j 1, Pi.single l 1]) =
    EllipticPairTailTrace.value X d
      ((request X).restrictions.col j) ((request X).restrictions.col l) • x := by
  have cut (n : ℕ) (hn : 1 < n) (z : C.H 1 (Fin 2)) (hz : z ∈ (C.H 1 (Fin 2)).degree n) :
      test z = 0 := by
    rcases eq_or_lt_of_le (show 2 ≤ n from hn) with rfl | h
    · exact h₂ z hz
    · rw [C.eq_zero_of_dimension_lt 1 _ stable n z hz h, map_zero]
  have loop : test (N.push 0 _ stable 1) = 0 := by
    rw [ellipticBoundary, map_smul] at hl
    exact (smul_eq_zero.mp hl).resolve_left (by norm_num)
  have ht : test (Z.map (StrataModule.basis tail)) = x := by
    rw [D.separating]
    simp only [attach, EllipticPairStabilization.rationalTail_eq, and_self, if_true] at hδ
    exact hδ
  rw [map_packet X d hb f jet Z j l test cut, sum_frame, ← PairDivisor.tail_sum X d hb jet native]
  simp only [D.fundamental, D.kappa, D.cotangent, D.loop, h₁, hκ, hψ, loop, ht,
    smul_zero, zero_add, add_zero, add_smul, add_assoc]

end AxiomaticGW.GKM.GeneratorProjection
