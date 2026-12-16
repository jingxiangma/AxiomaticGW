/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGraphNaturality
public import AxiomaticGW.GKM.SurfaceSeparatingConvolution

/-! # Exchange of the two sides of a separating cut

Both components carry the same idempotent at the node. Their graph weights
commute in the finite Novikov ring, while exchanging the two realized classes
swaps the tensor factors. Thus a geometric sewing identity in either order
implies the other under relabelling of the ambient realization.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovGraphAction

open GiventalNovikovJet GiventalNovikovEdge

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n l r : ℕ}
    {g h : ι → NovikovSeries D K} {R : ℕ → Matrix ι ι (NovikovSeries D K)}
    {T : ℕ → ι → NovikovSeries D K} {S U : Type} [Fintype S] [Fintype U]
    {C : StableCurveCohomology K}

/-- Swapping the branches preserves the rational graph symmetry factors. -/
local instance separatingSwapAlgebra : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

/-- Exchanging both graph sums interchanges the tensor factors at every retained curve. -/
theorem separatingCut_swap (c : Certified D E n g h R T) (β : B) (hb : β ∈ D.bounded E)
    (V : StrataRealization C l (Option S)) (W : StrataRealization C r (Option U))
    (a : S → ι → NovikovSeries D K) (b : U → ι → NovikovSeries D K) :
    Algebra.TensorProduct.comm K _ _ (separatingCut c β hb V W a b) =
      separatingCut c β hb W V b a := by
  simp only [separatingCut, map_sum, map_smul, Algebra.TensorProduct.comm_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  apply congrArg (· • _)
  apply congrArg (coeffAt ⟨β, hb⟩)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact congrArg (project D E (h i) * ·) (mul_comm _ _)

private theorem congr_graphClass (c : Certified D E n g h R T) (β : B) (hb : β ∈ D.bounded E)
    {d d' : ℕ} (e : d = d') (Z : StrataRealization C d S) (a : S → ι → NovikovSeries D K) :
    EvenGradedAlgebra.congr (congrArg (fun k ↦ C.H k S) e) (graphClass c β hb d Z a) =
      graphClass c β hb d' (e ▸ Z) a := by
  cases e
  rfl

/-- Transfer a separating sewing law to the opposite order of the labelled components.
Only the ambient realization changes, by the canonical exchange of the two label sets. -/
theorem separating_sewing_swap (c : Certified D E n g h R T) (β : B) (hb : β ∈ D.bounded E)
    (s : StableArity l (Option S)) (t : StableArity r (Option U))
    (Z : StrataRealization C (l + r) (S ⊕ U)) (Z' : StrataRealization C (r + l) (U ⊕ S))
    (V : StrataRealization C l (Option S)) (W : StrataRealization C r (Option U))
    (hrel : (Nat.add_comm l r ▸ Z : StrataRealization C (r + l) (S ⊕ U)).RelabelCompatible Z'
      (Nat.add_comm l r ▸ s.separating t) (t.separating s) (Equiv.sumComm S U))
    (hold : ∀ a, C.separating l r S U s t (graphClass c β hb (l + r) Z a) =
      separatingCut c β hb V W (a ∘ Sum.inl) (a ∘ Sum.inr))
    (a : U ⊕ S → ι → NovikovSeries D K) :
    C.separating r l U S t s (graphClass c β hb (r + l) Z' a) =
      separatingCut c β hb W V (a ∘ Sum.inl) (a ∘ Sum.inr) := by
  have eq := DFunLike.congr_fun (C.separating_swap l r S U s t)
    (graphClass c β hb (l + r) Z (a ∘ Equiv.sumComm S U))
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, hold, separatingCut_swap] at eq
  rw [congr_graphClass c β hb (Nat.add_comm l r) Z] at eq
  have rename := (factors c).graphClass_relabel (coeffAt ⟨β, hb⟩) _ _ _ _ _ hrel a
  rw [graphClass, rename] at eq
  exact eq.symm

end AxiomaticGW.GKM.GiventalNovikovGraphAction
