/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfacePacketBoundaryComparison
public import AxiomaticGW.GKM.GiventalCrossedRefinement

/-! # Removing crossed rational tails from the actual surface discrepancy

The specified curve coefficient weights the remaining input strata. A relabelled
crossed rational-tail source may be erased, with its full kappa and labelled
cotangent decorations, whether or not it occurs at the retained order.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified
open GiventalBoundaryType GiventalRefinementPacket GiventalRefinementSeparatingRealization
open PsiBoundaryExpansion

variable {Λ K ι : Type*} [AddCancelCommMonoid Λ] [DecidableEq Λ] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid Λ} {E n : ℕ}
    {metric v u : ι → NovikovSeries D K} {P Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (frame : GiventalNovikovFrame.Certified D E metric P Q η u)
    (c : GiventalNovikovJet.Certified D E n metric v R T) (β : Λ) (hβ : β ∈ D.bounded E)
    {S : Type} [Fintype S] {C : StableCurveCohomology K}

open Classical in
/-- Remove a submitted crossed decorated rational-tail input from the discrepancy
for the specified full curve class. Positive genus may witness the absence
of complementary old markings on either boundary factor. -/
theorem surface_separating_erase_crossed (B : OrderedBoundary S) (h : left B ≠ right B)
    (a : S → ι → NovikovSeries D K) {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    {N : NonseparatingPushforward C I} (ψ : PsiClasses C) (G : GluingForgetfulCompatibility F N)
    (Sq : ForgetfulSquareCompatibility U F) (Kψ : PsiForgetFormula ψ)
    (hK : TailCompatible Kψ F N) (H : TailForgetCompatible C)
    (Z : ∀ j V, [Fintype V] → StrataRealization C j V)
    {M Tm : Type} [Fintype M] [Fintype Tm]
    (m : StableArity B.graph.totalGenus (Option M)) (k : StableArity 0 (Option Tm))
    (q : M ⊕ Tm ≃ S) (α σ : ℕ+ →₀ ℕ) (p : Option M → ℕ) (b : Option Tm → ℕ)
    (hs : (Z _ (Option M)).SeparatingCompatible (Z 0 (Option Tm)) (Z _ (M ⊕ Tm)) F m k)
    (hr : (Z _ (M ⊕ Tm)).RelabelCompatible (Z _ S) (m.separating k)
      ((StableArity.equiv q).mp (m.separating k)) q)
    (hc : ∀ (V : Type) [Fintype V] (s : StableArity 0 V),
      (Z 0 V).CorollaForgetfulCompatible (Z 0 (Option V)) U s)
    (hψ : ∀ (V : Type) [Fintype V] (s : StableArity 0 V), (Z 0 V).LegPsiCompatible ψ s)
    (h₁ : ∀ (V : Type) [Fintype V] (s : StableArity 0 V),
      (Z 0 V).map (StrataModule.basis (TautologicalStratum.fundamental 0 V s)) = 1)
    (xl : ∃ t, B.graph.legVertex (q (.inr t)) = left B)
    (xr : ∃ t, B.graph.legVertex (q (.inr t)) = right B)
    (ml : 0 < B.graph.genus (left B) ∨ ∃ a, B.graph.legVertex (q (.inl a)) = left B)
    (mr : 0 < B.graph.genus (right B) ∨ ∃ a, B.graph.legVertex (q (.inl a)) = right B) :
    let x := ((TautologicalStratum.oneVertex _ _ m α p).separating
      (TautologicalStratum.oneVertex 0 _ k σ b)).relabel q
    let d := StableArity.dimension (B.graph.genus (left B)) (Option (Mark B (left B))) +
      StableArity.dimension (B.graph.genus (right B)) (Option (Mark B (right B)))
    let L := realize B (Z _ _) (Z _ _) h
    geometricPullback B C h (frame.surfaceClass c β hβ B.graph.totalGenus (Z _ _) a) -
      L (frame.surfaceBoundaryCurve c β hβ B.graph.totalGenus a B) =
      ∑ y ∈ (frame.surfaceBoundaryInputs c β hβ B.graph.totalGenus d a).erase x,
        frame.surfaceTermWeight c β hβ y a •
          (geometricPullback B C h ((Z _ _).map (StrataModule.basis y)) -
            L (extend K (rawBasis y B))) := by
  dsimp only
  rw [frame.surface_separating_discrepancy c β hβ B h (Z _ _) (Z _ _) (Z _ _) a]
  apply (Finset.sum_erase _ _).symm
  rw [GiventalCrossedRefinement.pullback_eq_realize_kappa B h k q U F ψ G Sq Kψ hK H Z
    m α σ p b hs hr hc hψ h₁ xl xr ml mr, sub_self, smul_zero]

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
