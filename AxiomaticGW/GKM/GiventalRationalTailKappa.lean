/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRationalBoundaryLifts
public import AxiomaticGW.Tautological.ForgetfulKappa

/-! # Positive kappa classes on a rational-tail boundary

At a three-point tail the forgetful comparison reduces to the section identity.
Adding one tail mark adds the same new cotangent power upstairs and on the
rational component. This derives the labelled pullback as a class in the tensor
product without a nondegeneracy assumption. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalRationalTailKappa
open PsiBoundaryExpansion
open scoped TensorProduct

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I) (P : PsiClasses C)
    {g h : ℕ} {S T : Type} [Fintype S] [Fintype T]

private def Splits (s : StableArity g (Option S)) (t : StableArity h (Option T)) (m : ℕ) : Prop :=
  C.separating g h S T s t (P.kappa U (g + h) _ (s.separating t) m) =
    P.kappa U g _ s m ⊗ₜ[K] (1 : C.H h (Option T)) +
      (1 : C.H g (Option S)) ⊗ₜ[K] P.kappa U h _ t m

private theorem transport {S' T' : Type} [Fintype S'] [Fintype T']
    (s : StableArity g (Option S)) (t : StableArity h (Option T))
    (s' : StableArity g (Option S')) (t' : StableArity h (Option T'))
    (e : S ≃ S') (b : T ≃ T') (m : ℕ) (old : Splits U P s t m) : Splits U P s' t' m := by
  unfold Splits at old
  have hn := DFunLike.congr_fun (C.separating_natural g h S T S' T' s t s' t' e b)
    (P.kappa U (g + h) _ (s.separating t) m)
  simp only [AlgHom.comp_apply, old, map_add, Algebra.TensorProduct.map_tmul,
    AlgEquiv.toAlgHom_apply, P.kappa_rename, map_one] at hn
  exact hn.symm

private theorem congr_kappa {a b : ℕ} (e : a = b) (s : StableArity a S) (m : ℕ) :
    EvenGradedAlgebra.congr (congrArg (fun k ↦ C.H k S) e) (P.kappa U a S s m) =
      P.kappa U b S (e ▸ s) m := by
  cases e
  rfl

private theorem swap (s : StableArity g (Option S)) (t : StableArity h (Option T))
    (m : ℕ) (old : Splits U P s t m) : Splits U P t s m := by
  unfold Splits at old
  have hn := DFunLike.congr_fun (C.separating_swap g h S T s t)
    (P.kappa U (g + h) _ (s.separating t) m)
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, old, map_add,
    Algebra.TensorProduct.comm_tmul] at hn
  rw [congr_kappa U P (Nat.add_comm g h) (s.separating t) m, P.kappa_rename] at hn
  exact hn.symm.trans (add_comm ..)

variable {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    (Q : ForgetfulSquareCompatibility U F) (Kψ : PsiForgetFormula P)
    (hK : TailCompatible Kψ F N) (H : TailForgetCompatible C)

include Q Kψ hK H in
private theorem pair (s : StableArity g (Option S)) (m : ℕ) (hm : 0 < m) :
    Splits U P tailStable s m := by
  classical
  letI : DecidableEq (Option S) := Classical.decEq _
  let i := (none : Option S)
  let l := tailMainStable s i
  have eq := congrArg (tailRestriction C s i) (Q.forget_kappa N P Kψ hK H g _ s m)
  rw [H, P.kappa_rename, map_sub, map_pow] at eq
  have hz : tailRestriction C s i (P.psi g (Option (Option S)) s.option none) = 0 := by
    let e := tailLabels i
    have hp := P.rename_psi g _ _ (l.separating tailStable) s.option e (.inr true)
    change _ = P.psi g _ s.option none at hp
    simp only [tailRestriction, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
    rw [← hp, AlgEquiv.symm_apply_apply]
    have hs : C.separating g 0 _ Bool l tailStable (P.psi g _ (l.separating tailStable)
        (.inr true)) = (1 : C.H g _) ⊗ₜ[K] P.psi 0 _ tailStable (some true) :=
      P.separating_psi_right g 0 _ _ l tailStable true
    rw [hs]
    rw [C.eq_zero_of_dimension_lt _ _ tailStable 1 _ (P.psi_degree ..)
      (by norm_num [StableArity.dimension]), TensorProduct.tmul_zero]
  rw [hz, zero_pow (by omega : m ≠ 0), sub_zero] at eq
  have hk := C.eq_zero_of_dimension_lt 0 _ tailStable m _ (P.kappa_degree U 0 _ tailStable m)
    (by simpa only [StableArity.dimension, Fintype.card_option, Fintype.card_bool] using hm)
  have old : Splits U P l tailStable m := by
    unfold Splits
    rw [hk, TensorProduct.tmul_zero, add_zero (P.kappa U g _ l m ⊗ₜ[K] _)]
    have hr := P.kappa_rename U g _ _ (l.separating tailStable) s.option (tailLabels i) m
    rw [← hr] at eq
    simp only [tailRestriction, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
      AlgEquiv.symm_apply_apply] at eq
    convert eq.symm using 1
    congr 2
  let e : S ≃ {j : Option S // j ≠ i} := (Equiv.optionIsSomeEquiv S).symm.trans
    (Equiv.subtypeEquivRight fun _ ↦ Option.isSome_iff_ne_none)
  exact swap U P s tailStable m
    (transport U P l tailStable s tailStable e.symm (Equiv.refl _) m old)

include Q Kψ hK H in
private theorem more (k : StableArity 0 (Option T)) (s : StableArity g (Option S)) (m : ℕ)
    (old : Splits U P k s m) : Splits U P k.option s m := by
  let f := GiventalTailSewing.leftRestriction k s C
  let a := C.rename 0 _ _ k.option k.option (swapDoubleOption T)
  let idS : C.H g (Option S) ≃ₐ[K] C.H g (Option S) := AlgEquiv.refl
  let A := Algebra.TensorProduct.congr a idS
  have eq := congrArg f (Q.forget_kappa N P Kψ hK H (0 + g) _ (k.separating s) m)
  have ff (b : C.H (0 + g) (T ⊕ S)) : f (C.forget (0 + g) _ (k.separating s) b) =
      Algebra.TensorProduct.map (C.forget 0 _ k) (AlgHom.id K _) (C.separating 0 g T S k s b) :=
    (DFunLike.congr_fun (C.forget_separating_left 0 g T S k s) b).symm
  rw [ff, old, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    Q.forget_kappa N P Kψ hK H, map_one, map_one, AlgHom.id_apply,
    TensorProduct.sub_tmul, map_sub, map_pow] at eq
  have p : f (P.psi (0 + g) _ (k.separating s).option none) =
      P.psi 0 _ k.option none ⊗ₜ[K] (1 : C.H g (Option S)) := by
    simp only [f, GiventalTailSewing.leftRestriction, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
      P.rename_psi]
    change Algebra.TensorProduct.map _ _ (C.separating 0 g (Option T) S k.option s
      (P.psi _ _ _ (.inl none))) = _
    rw [P.separating_psi_left, Algebra.TensorProduct.map_tmul, map_one,
      AlgEquiv.toAlgHom_apply, P.rename_psi]
    rfl
  rw [p, Algebra.TensorProduct.tmul_pow, one_pow] at eq
  unfold Splits
  apply A.injective
  have fk : f (P.kappa U (0 + g) _ (k.separating s).option m) =
      A (C.separating 0 g (Option T) S k.option s (P.kappa U (0 + g) _ (k.option.separating s) m))
      := by simp only [f, GiventalTailSewing.leftRestriction, AlgHom.comp_apply,
        AlgEquiv.toAlgHom_apply, P.kappa_rename, A, Algebra.TensorProduct.congr_apply,
        idS, AlgEquiv.refl_toAlgHom, a]
  rw [fk] at eq
  simp only [A, Algebra.TensorProduct.congr_apply, idS, AlgEquiv.refl_toAlgHom,
    a, map_add, Algebra.TensorProduct.map_tmul, AlgEquiv.toAlgHom_apply,
    P.kappa_rename, map_one, AlgHom.id_apply] at eq ⊢
  linear_combination -eq

include Q Kψ hK H in
/-- Positive kappa of the glued curve pulls back to the sum of the two component
kappa classes for any labelled rational tail and any stable main vertex. -/
theorem pullback (k : StableArity 0 (Option T)) (s : StableArity g (Option S)) (m : ℕ)
    (hm : 0 < m) :
    C.separating 0 g T S k s (P.kappa U (0 + g) _ (k.separating s) m) =
      P.kappa U 0 _ k m ⊗ₜ[K] (1 : C.H g (Option S)) +
        (1 : C.H 0 (Option T)) ⊗ₜ[K] P.kappa U g _ s m := by
  classical
  change Splits U P k s m
  generalize hc : Fintype.card T = n
  induction n using Nat.strong_induction_on generalizing T with
  | h n ih =>
    have two : 2 ≤ Fintype.card T := by
      simp only [StableArity, Nat.mul_zero, zero_add, Fintype.card_option] at k
      omega
    by_cases small : n = 2
    · exact transport U P tailStable s k s (Fintype.equivOfCardEq (by
        rw [Fintype.card_bool, hc, small])) (Equiv.refl _) m (pair U P Q Kψ hK H s m hm)
    obtain ⟨t⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card T by omega)
    let T' := {i : T // i ≠ t}
    let e : Option T' ≃ T := Equiv.optionSubtypeNe t
    have card : Fintype.card T' + 1 = n := by
      simpa only [Fintype.card_option, hc] using Fintype.card_congr e
    have k' : StableArity 0 (Option T') := by
      simp only [StableArity, Nat.mul_zero, zero_add, Fintype.card_option]
      omega
    exact transport U P k'.option s k s e (Equiv.refl _) m
      (more U P Q Kψ hK H k' s m (ih _ (by omega) k' rfl))

include Q Kψ hK H in
/-- The same restriction with the main component in the first tensor factor. -/
theorem pullback_right (s : StableArity g (Option S)) (k : StableArity 0 (Option T)) (m : ℕ)
    (hm : 0 < m) :
    C.separating g 0 S T s k (P.kappa U g _ (s.separating k) m) =
      P.kappa U g _ s m ⊗ₜ[K] (1 : C.H 0 (Option T)) +
        (1 : C.H g (Option S)) ⊗ₜ[K] P.kappa U 0 _ k m :=
  swap U P k s m (pullback U P Q Kψ hK H k s m hm)

end AxiomaticGW.GKM.GiventalRationalTailKappa
