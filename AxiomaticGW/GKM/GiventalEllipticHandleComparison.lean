/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticHandlePartitions

/-! # Realizing the ordered elliptic handle computation over the packet field -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalRefinementHandleRealization
open GiventalRefinementOrbits GiventalRefinementPacket

variable {S : Type} [Fintype S] {K : Type*} [CommRing K] [Algebra ℚ K]
  {C : StableCurveCohomology K} {g : ℕ}

attribute [local instance] strataRealizationModule

/-- Scalar extension and realization commute with cutting the rational orbit sum. -/
theorem realize_extend (Z : StrataRealization C g (Option (Option S))) (r : MarkedClass S →₀ ℚ) :
    realize Z (extend K r) = Z.map (cut g r) := by
  induction r using Finsupp.induction_linear with
  | zero => simp only [extend, Finsupp.mapRange_zero, map_zero]
  | add f h hf hh =>
    have add : extend K (f + h) = extend K f + extend K h :=
      Finsupp.mapRange_add (map_add (algebraMap ℚ K)) f h
    rw [add, map_add, map_add, map_add, hf, hh]
  | single q b =>
    rw [extend, Finsupp.mapRange_single, realize_single, cut_single, map_smul]
    cases cutStratum g q <;> simp only [Option.elim_none, Option.elim_some, map_zero, smul_zero]
    rfl

end AxiomaticGW.GKM.GiventalRefinementHandleRealization

namespace AxiomaticGW.GKM.GiventalEllipticHandleComparison
open GiventalRefinementOrbits GiventalRefinementPacket GiventalRefinementHandleRealization
open GiventalEllipticSelfPullback GiventalEllipticHandleExpansion GiventalHandleSelfNormal
open GiventalNodeFactorization GiventalBoundaryType PsiBoundaryExpansion

variable {S : Type} [Fintype S] {K : Type*} [CommRing K] [Algebra ℚ K]
  {C : StableCurveCohomology K} {I : StableCurveIntegration C}
  {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}

attribute [local instance] strataRealizationModule

/-- The full formal raw loop divisor, after its ordered cut, is the geometric
self-pullback. The signed shared node and all transverse divisors match before integration. -/
theorem realize_raw_loop (s : StableArity 1 S) (B : GluingForgetfulCompatibility F N)
    (P : PsiClasses C) (Kψ : PsiForgetFormula P) (hK : TailCompatible Kψ F N)
    (Z : ∀ j V, [Fintype V] → StrataRealization C j V)
    (hp : (Z 0 (Option (Option S))).LegPsiCompatible P (StableArity.double_option_iff.mpr s))
    (h₁ : (Z 0 (Option (Option S))).map (StrataModule.basis
      (TautologicalStratum.fundamental 0 _ (StableArity.double_option_iff.mpr s))) = 1)
    (n : ℕ) (e : Old n ≃ S) (hz : ∀ i, (labelled n e i).expression.Compatible Z F N) :
    realize (Z 0 _) (extend K (rawBasis (loop (StableArity.double_option_iff.mpr s)).stratum
      (OrderedBoundary.handle s))) = C.nonseparating 0 S s (N.push 0 S s 1) := by
  classical
  have add (f k : MarkedClass S →₀ ℚ) : extend K (f + k) = extend K f + extend K k :=
    Finsupp.mapRange_add (map_add (algebraMap ℚ K)) f k
  have hg := (loop (StableArity.double_option_iff.mpr s)).graph_totalGenus
  rw [raw_loop, add, map_add, realize_normal s _ P hp h₁, realize_extend,
    GiventalEllipticHandlePartitions.cut_sum _ rfl hg n e, map_sum,
    raw_self_pullback F s B P Kψ hK n e]
  simp only [neg_smul, two_smul, map_add, add_right_inj]
  apply Finset.sum_congr rfl
  intro i _
  rw [(labelled n e i).expression.map_stratum_eq_classValue Z F N (hz i)]
  rfl

end AxiomaticGW.GKM.GiventalEllipticHandleComparison
