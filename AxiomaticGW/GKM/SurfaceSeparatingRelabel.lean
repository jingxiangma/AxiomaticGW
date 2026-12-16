/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfaceSeparatingConvolution
public import AxiomaticGW.GKM.GiventalGraphNaturality

/-! # Independent relabelling of a separating cut

Each component can be renamed independently while keeping its node flag
at `none`. The graph coefficients, including the moving inverse metric,
are unchanged. Naturality of separating pullback then transports a sewing
identity to arbitrary equivalent sets of labels.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovGraphAction

open TautologicalStratum GiventalNovikovEdge GiventalNovikovJet GiventalGraphAction
open GiventalNodeFactorization (insertFlag)

private theorem sum_relabel {S U : Type} [Fintype S] [Fintype U] {l n : ℕ}
    {d : DecidableEq S} {d' : DecidableEq U} {M : Type*} [AddCommMonoid M]
    {p : TautologicalStratum l S → M} {q : TautologicalStratum l U → M}
    (e : S ≃ U) (h : ∀ x, p x = q (x.relabel e)) :
    ∑ x ∈ @boundedStrata S _ d l n, p x = ∑ y ∈ @boundedStrata U _ d' l n, q y := by
  apply Finset.sum_nbij' (·.relabel e) (·.relabel e.symm)
  · intro x hx
    rw [mem_boundedStrata, relabel_codimension]
    exact (mem_boundedStrata ..).mp hx
  · intro y hy
    rw [mem_boundedStrata, relabel_codimension]
    exact (mem_boundedStrata ..).mp hy
  · intro x _
    rw [relabel_trans, Equiv.self_trans_symm, relabel_refl]
  · intro y _
    rw [relabel_trans, Equiv.symm_trans_self, relabel_refl]
  · exact fun x _ ↦ h x

private theorem flag_relabel {S U : Type} {ι A : Type*} [DecidableEq ι] [CommRing A]
    (e : S ≃ U) (i : ι) (a : S → ι → A) :
    insertFlag i (a ∘ e.symm) ∘ e.optionCongr = insertFlag i a := by
  funext t
  cases t with
  | none => rfl
  | some t =>
    change a (e.symm (e t)) = a t
    rw [Equiv.symm_apply_apply]

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n l r : ℕ}
    {g h : ι → NovikovSeries D K} {R : ℕ → Matrix ι ι (NovikovSeries D K)}
    {T : ℕ → ι → NovikovSeries D K} {C : StableCurveCohomology K}
    {S U S' U' : Type} [Fintype S] [Fintype U] [Fintype S'] [Fintype U']
    (c : Certified D E n g h R T) (β : B) (hb : β ∈ D.bounded E)
    (V : StrataRealization C l (Option S)) (W : StrataRealization C r (Option U))
    (V' : StrataRealization C l (Option S')) (W' : StrataRealization C r (Option U'))
    (s : StableArity l (Option S)) (t : StableArity r (Option U))
    (s' : StableArity l (Option S')) (t' : StableArity r (Option U'))
    (e : S ≃ S') (f : U ≃ U')
    (hV : V.RelabelCompatible V' s s' e.optionCongr)
    (hW : W.RelabelCompatible W' t t' f.optionCongr)

/-- Rational graph weights for both sides of the cut. -/
local instance separatingRelabelRat : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

include hV hW

/-- Renaming both tensor factors agrees with evaluating the cut on the
transported insertions, at the same effective class. -/
theorem separatingCut_relabel (a : S → ι → NovikovSeries D K) (b : U → ι → NovikovSeries D K) :
    Algebra.TensorProduct.map (C.rename l _ _ s s' e.optionCongr).toAlgHom
        (C.rename r _ _ t t' f.optionCongr).toAlgHom (separatingCut c β hb V W a b) =
      separatingCut c β hb V' W' (a ∘ e.symm) (b ∘ f.symm) := by
  unfold separatingCut
  rw [map_sum]
  apply sum_relabel e.optionCongr
  intro x
  rw [map_sum]
  apply sum_relabel f.optionCongr
  intro y
  simp only [map_smul, Algebra.TensorProduct.map_tmul, AlgEquiv.toAlgHom_apply,
    Factors.stratumCoefficient_relabel, flag_relabel, hV x, hW y]

/-- A separating sewing identity proved for one labelling applies to every
pair of equivalent marking sets with compatible realizations. -/
theorem separating_sewing_relabel
    (Z : StrataRealization C (l + r) (S ⊕ U)) (Z' : StrataRealization C (l + r) (S' ⊕ U'))
    (hZ : Z.RelabelCompatible Z' (s.separating t) (s'.separating t') (e.sumCongr f))
    (sew : ∀ a : S ⊕ U → ι → NovikovSeries D K,
      C.separating l r S U s t (graphClass c β hb (l + r) Z a) =
        separatingCut c β hb V W (a ∘ Sum.inl) (a ∘ Sum.inr))
    (a' : S' ⊕ U' → ι → NovikovSeries D K) :
    C.separating l r S' U' s' t' (graphClass c β hb (l + r) Z' a') =
      separatingCut c β hb V' W' (a' ∘ Sum.inl) (a' ∘ Sum.inr) := by
  let a := a' ∘ (e.sumCongr f)
  have natural := DFunLike.congr_fun (C.separating_natural l r S U S' U' s t s' t' e f)
    (graphClass c β hb (l + r) Z a)
  have rename : C.rename (l + r) _ _ (s.separating t) (s'.separating t') (e.sumCongr f)
      (graphClass c β hb (l + r) Z a) = graphClass c β hb (l + r) Z' a' :=
    (factors c).graphClass_relabel (coeffAt ⟨β, hb⟩) Z Z' _ _ _ hZ a'
  have left : (a ∘ Sum.inl) ∘ e.symm = a' ∘ Sum.inl := by
    funext i
    change a' (.inl (e (e.symm i))) = a' (.inl i)
    rw [Equiv.apply_symm_apply]
  have right : (a ∘ Sum.inr) ∘ f.symm = a' ∘ Sum.inr := by
    funext j
    change a' (.inr (f (f.symm j))) = a' (.inr j)
    rw [Equiv.apply_symm_apply]
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, rename, sew,
    separatingCut_relabel c β hb V W V' W' s t s' t' e f hV hW, left, right] at natural
  exact natural.symm

end AxiomaticGW.GKM.GiventalNovikovGraphAction
