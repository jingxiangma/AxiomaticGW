/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfacePacketExternalCotangents
public import AxiomaticGW.GKM.GiventalEllipticTailClassification
public import AxiomaticGW.GKM.GiventalEllipticDecoratedTailCut

/-! # Removing all κ-free elliptic rational tails from a surface packet comparison -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified

open GiventalBoundaryType GiventalRefinementPacket GiventalRefinementHandleRealization
open GiventalNodeFactorization GiventalEllipticSelfPullback GiventalEllipticDivisorShapes
open GiventalEllipticTailCut PsiBoundaryExpansion

variable {Λ K ι : Type*} [AddCancelCommMonoid Λ] [DecidableEq Λ] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid Λ} {E n : ℕ}
    {m v u : ι → NovikovSeries D K} {P Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (frame : Certified D E m P Q η u) (c : GiventalNovikovJet.Certified D E n m v R T)
    (β : Λ) (hb : β ∈ D.bounded E) {S : Type} [Fintype S]
    {C : StableCurveCohomology K} {I : StableCurveIntegration C}

variable (U : ForgetfulPushforward C I) (ψ : PsiClasses C)
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    (Sq : ForgetfulSquareCompatibility U F) (Kψ : PsiForgetFormula ψ)
    (hK : TailCompatible Kψ F N)
    (H : TailForgetCompatible C) (G : GluingForgetfulCompatibility F N)
    (Z : ∀ l V, [Fintype V] → StrataRealization C l V)
    (hc : ∀ l (V : Type) [Fintype V] (s : StableArity l V),
      (Z l V).CorollaForgetfulCompatible (Z l (Option V)) U s)
    (hp : ∀ l (V : Type) [Fintype V] (s : StableArity l V), (Z l V).LegPsiCompatible ψ s)
    (h₁ : ∀ l (V : Type) [Fintype V] (s : StableArity l V),
      (Z l V).map (StrataModule.basis (TautologicalStratum.fundamental l V s)) = 1)
    (s : StableArity 1 S) (hz : (Z 0 (Option (Option S))).NonseparatingCompatible (Z 1 S) N s)
    (j : ℕ) (labels : Old j ≃ S)
    (hsep : ∀ i, (labelled j labels i).expression.Compatible Z F N)
    (tail : ∀ {M V : Type} [Fintype M] [Fintype V] (h : StableArity 1 (Option M))
      (k : StableArity 0 (Option V)) (e : M ⊕ V ≃ S),
      ((bridge h k).relabel e).Compatible Z F N ∧ (cutTail h k e).Compatible Z F N)

variable (cotTail : ∀ {M V : Type} [Fintype M] [Fintype V] (h : StableArity 1 (Option M))
      (k : StableArity 0 (Option V)) (e : M ⊕ V ≃ S),
      ((bridge h k).relabel e).CotangentCompatible Z ψ ∧ (cutTail h k e).CotangentCompatible Z ψ)

include Sq hK H G hc hp h₁ hz hsep tail cotTail

open GiventalRefinementExternalPsi

open Classical in
/-- At every finite jet order the geometric and formal restrictions agree on every
κ-free elliptic rational tail, even with different cotangent powers at its two
attaching flags. The remaining sum retains the original curve and state weights. -/
theorem surface_elliptic_handle_decorated_remainder (a : S → ι → NovikovSeries D K) :
    let B := OrderedBoundary.handle s
    let L := realize (Z 0 (Option (Option S)))
    let err (x : TautologicalStratum 1 S) :=
      C.nonseparating 0 S s ((Z 1 S).map (StrataModule.basis x)) - L (extend K (rawBasis x B))
    let xs := (frame.surfaceBoundaryInputs c β hb 1 (StableArity.dimension 0 (Option (Option S))) a)
      |>.filter (fun x ↦ 0 < x.edgeCount ∧ 1 < x.withoutLegPsi.codimension ∧
        ¬ (x.edgeCount = 1 ∧ x.vertexCount = 2 ∧ x.kappaCodimension = 0))
    C.nonseparating 0 S s (frame.surfaceClass c β hb 1 (Z 1 S) a) -
      L (frame.surfaceBoundaryCurve c β hb 1 a B) =
      ∑ x ∈ xs, frame.surfaceTermWeight c β hb x a • (err x.withoutLegPsi *
        ψ.monomial 0 _ (StableArity.double_option_iff.mpr s)
          (PsiClasses.nonseparatingPowers x.legPowers)) := by
  dsimp only
  rw [frame.surface_elliptic_handle_internal_remainder c β hb U ψ Sq Kψ hK H G Z hc hp h₁ s hz
    j labels hsep tail a]
  symm
  apply Finset.sum_subset
  · intro x hx
    obtain ⟨mem, edge, deg, _⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨mem, edge, deg⟩
  · intro x hx hno
    obtain ⟨mem, edge, deg⟩ := Finset.mem_filter.mp hx
    have shape : x.edgeCount = 1 ∧ x.vertexCount = 2 ∧ x.kappaCodimension = 0 :=
      by_contra fun no ↦ hno (Finset.mem_filter.mpr ⟨mem, edge, deg, no⟩)
    obtain ⟨t, h, k, p, q, eq⟩ := exists_decorated_tail s x shape.1 shape.2.1 shape.2.2
    rw [← handle_difference_withoutLegPsi s (Z 1 S) (Z 0 _) ψ (hp 1 _ _) (hp 0 _ _) x, eq]
    dsimp only
    rw [decorated_tail_comparison h k (tailEquiv t.val) p q s G ψ Kψ hK H Z
        (tail h k _).1 (cotTail h k _).1 (tail h k _).2 (cotTail h k _).2,
      sub_self, smul_zero]

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
