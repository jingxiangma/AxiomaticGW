/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfacePacketNodalComparison
public import AxiomaticGW.GKM.GiventalCoincidentRationalGeometry
public import AxiomaticGW.GKM.GiventalCrossedRefinement

/-! # The remaining geometric discrepancy on a separating normalization

This packet formula simultaneously removes the smooth inputs, all inputs on a
coincident rational boundary, and crossed rational tails. The latter two tests
are stated entirely in terms of labelled graphs, genera and decorations. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified
open GiventalBoundaryType GiventalRefinementPacket GiventalRefinementSeparatingRealization
open GiventalCorollaSeparatingRealization PsiBoundaryExpansion

variable {S : Type} [Fintype S]

/-- Rational one-edge inputs whose full pullback has a geometric comparison:
the prescribed rational boundary itself, or a labelled rational tail which
crosses the prescribed partition. Independent graph numberings are allowed. -/
inductive ComparedRationalInput (B : OrderedBoundary S) :
    TautologicalStratum B.graph.totalGenus S → Prop where
  | coincident (D : DecoratedStableGraph S) (i : D.graph.Iso B.graph)
      (rational : B.graph.genus (left B) = 0 ∨ B.graph.genus (right B) = 0) :
      ComparedRationalInput B (TautologicalStratum.mk D i.totalGenus_eq)
  | crossed {M T : Type} [Fintype M] [Fintype T] (m : StableArity B.graph.totalGenus (Option M))
      (k : StableArity 0 (Option T)) (q : M ⊕ T ≃ S) (α σ : ℕ+ →₀ ℕ)
      (p : Option M → ℕ) (b : Option T → ℕ)
      (xl : ∃ t, B.graph.legVertex (q (.inr t)) = left B)
      (xr : ∃ t, B.graph.legVertex (q (.inr t)) = right B)
      (ml : 0 < B.graph.genus (left B) ∨ ∃ a, B.graph.legVertex (q (.inl a)) = left B)
      (mr : 0 < B.graph.genus (right B) ∨ ∃ a, B.graph.legVertex (q (.inl a)) = right B) :
      ComparedRationalInput B (((TautologicalStratum.oneVertex _ _ m α p).separating
        (TautologicalStratum.oneVertex 0 _ k σ b)).relabel q)

variable {Λ K ι : Type*} [AddCancelCommMonoid Λ] [DecidableEq Λ] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid Λ} {E n : ℕ}
    {metric v u : ι → NovikovSeries D K} {P Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (frame : GiventalNovikovFrame.Certified D E metric P Q η u)
    (c : GiventalNovikovJet.Certified D E n metric v R T) (β : Λ) (hβ : β ∈ D.bounded E)
    {C : StableCurveCohomology K}

variable (B : OrderedBoundary S) (h : left B ≠ right B)
    (a : S → ι → NovikovSeries D K) {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (ψ : PsiClasses C)
    (G : GluingForgetfulCompatibility F N) (Sq : ForgetfulSquareCompatibility U F)
    (Kψ : PsiForgetFormula ψ) (hK : TailCompatible Kψ F N) (H : TailForgetCompatible C)
    (J : ForgetfulSeparatingComposition U F)
    (Z : (j : ℕ) → (V : Type) → [Fintype V] → StrataRealization C j V)
    (hc : ∀ j (V : Type) [Fintype V] (s : StableArity j V),
      (Z j V).CorollaForgetfulCompatible (Z j (Option V)) U s)
    (hp : ∀ j (V : Type) [Fintype V] (s : StableArity j V), (Z j V).LegPsiCompatible ψ s)
    (h₁ : ∀ j (V : Type) [Fintype V] (s : StableArity j V),
      (Z j V).map (StrataModule.basis (TautologicalStratum.fundamental j V s)) = 1)
    (hr : ∀ {j} {V W : Type} [Fintype V] [Fintype W] (s : StableArity j V)
      (t : StableArity j W) (e : V ≃ W), (Z j V).RelabelCompatible (Z j W) s t e)
    (hs : ∀ {j k} {V W : Type} [Fintype V] [Fintype W] (s : StableArity j (Option V))
      (t : StableArity k (Option W)),
      (Z j (Option V)).SeparatingCompatible (Z k (Option W)) (Z (j + k) (V ⊕ W)) F s t)
    (dual : Function.Injective (fun y : Target B C ↦ fun z ↦
      I.tensorIntegral _ _ _ _ (firstStable B h) (secondStable B h) (y * z)))

include U F N ψ G Sq Kψ hK H J Z hc hp h₁ hr hs dual in
open Classical in
/-- For this curve coefficient, the discrepancy is supported only on the nodal
inputs outside the two rational comparisons. Each remaining summand retains its
actual coefficient and its two normalization classes. -/
theorem surface_separating_residual :
    let d := StableArity.dimension (B.graph.genus (left B)) (Option (Mark B (left B))) +
      StableArity.dimension (B.graph.genus (right B)) (Option (Mark B (right B)))
    let L := realize B (Z _ _) (Z _ _) h
    let nodal := (frame.surfaceBoundaryInputs c β hβ B.graph.totalGenus d a).filter
      (fun x ↦ 0 < x.edgeCount)
    geometricPullback B C h (frame.surfaceClass c β hβ B.graph.totalGenus (Z _ _) a) -
      L (frame.surfaceBoundaryCurve c β hβ B.graph.totalGenus a B) =
      ∑ x ∈ nodal with ¬ ComparedRationalInput B x,
        frame.surfaceTermWeight c β hβ x a •
          (geometricPullback B C h ((Z _ _).map (StrataModule.basis x)) -
           L (extend K (rawBasis x B))) := by
  dsimp only
  rw [frame.surface_separating_nodal_discrepancy c β hβ U ψ N Sq Kψ hK H G Z hc hp h₁ J B h a dual]
  symm
  apply Finset.sum_filter_of_ne
  intro x _ ne compared
  apply ne
  suffices e : geometricPullback B C h ((Z _ _).map (StrataModule.basis x)) =
      realize B (Z _ _) (Z _ _) h (extend K (rawBasis x B)) by
    rw [e, sub_self, smul_zero]
  cases compared with
  | coincident Y i rat =>
    exact GiventalCoincidentRationalGeometry.pullback_eq_realize U F ψ G Sq Kψ hK H Z hc hp h₁
      Y B i h rat (hr _ _ _) (hs _ _)
  | crossed m k q α σ p b xl xr ml mr =>
    exact GiventalCrossedRefinement.pullback_eq_realize_kappa B h k q U F ψ G Sq Kψ hK H Z
      m α σ p b (hs _ _) (hr _ _ _) (hc 0) (hp 0) (h₁ 0) xl xr ml mr

include U F N ψ G Sq Kψ hK H J Z hc hp h₁ hr hs dual in
/-- A finite graph coverage proof suffices to certify the entire geometric
boundary class in this curve. Coverage is checked only on nodal strata carrying
nonzero weight through the dimension of the normalization. -/
theorem surface_separating_of_rational_cover
    (cover : let d := StableArity.dimension (B.graph.genus (left B)) (Option (Mark B (left B))) +
        StableArity.dimension (B.graph.genus (right B)) (Option (Mark B (right B)))
      ∀ x ∈ frame.surfaceBoundaryInputs c β hβ B.graph.totalGenus d a,
        0 < x.edgeCount → ComparedRationalInput B x) :
    geometricPullback B C h (frame.surfaceClass c β hβ B.graph.totalGenus (Z _ _) a) =
      realize B (Z _ _) (Z _ _) h (frame.surfaceBoundaryCurve c β hβ B.graph.totalGenus a B) := by
  classical
  apply sub_eq_zero.mp
  rw [frame.surface_separating_residual c β hβ B h a U F N ψ G Sq Kψ hK H J Z hc hp h₁ hr hs dual]
  apply Finset.sum_eq_zero
  intro x hx
  obtain ⟨nodal, excluded⟩ := Finset.mem_filter.mp hx
  obtain ⟨member, edge⟩ := Finset.mem_filter.mp nodal
  exact (excluded (cover x member edge)).elim

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
