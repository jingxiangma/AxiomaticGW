/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalSeparatingRationalTail

/-! # Normal class of a labelled rational-tail divisor

Adding a marking to a rational tail splits the pullback of the old boundary
into its enlarged tail and a transverse divisor. On the normalization that
transverse divisor is precisely the collision of the new mark with the node.
It cancels the correction in the pullback of the old attaching cotangent.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalRationalTailNormal
open GiventalRationalTailRestriction GiventalSeparatingRationalTail PsiBoundaryExpansion
open scoped TensorProduct

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C} (F : SeparatingPushforward C I)
    {N : NonseparatingPushforward C I} (P : PsiClasses C)
    {g h : ℕ} {S T : Type} [Fintype S] [Fintype T]

private def Self (s : StableArity g (Option S)) (t : StableArity h (Option T)) : Prop :=
  C.separating g h S T s t (F.push g h S T s t (1 ⊗ₜ[K] 1)) =
    -(P.psi g _ s none ⊗ₜ[K] (1 : C.H h (Option T)) +
      (1 : C.H g (Option S)) ⊗ₜ[K] P.psi h _ t none)

private theorem transport {S' T' : Type} [Fintype S'] [Fintype T']
    (s : StableArity g (Option S)) (t : StableArity h (Option T))
    (s' : StableArity g (Option S')) (t' : StableArity h (Option T'))
    (e : S ≃ S') (a : T ≃ T') (H : Self F P s t) : Self F P s' t' := by
  have hp := F.push_rename g h S T S' T' s t s' t' e a (1 ⊗ₜ[K] 1)
  simp only [TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply, map_one] at hp
  have hn := DFunLike.congr_fun (C.separating_natural g h S T S' T' s t s' t' e a)
    (F.push g h S T s t (1 ⊗ₜ[K] 1))
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hn
  rw [H, ← hp, map_neg, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    map_one, map_one, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
    P.rename_psi, P.rename_psi] at hn
  exact hn.symm

private theorem swap (s : StableArity g (Option S)) (t : StableArity h (Option T))
    (H : Self F P s t) : Self F P t s := by
  have hp := F.push_swap g h S T s t (1 ⊗ₜ[K] 1)
  rw [TensorProduct.comm_tmul] at hp
  have hn := DFunLike.congr_fun (C.separating_swap g h S T s t) (F.push g h S T s t (1 ⊗ₜ[K] 1))
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hn
  rw [H, ← hp, map_neg, map_add, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul,
    add_comm] at hn
  exact hn.symm

private def surviving (M : Type) : {i : Option M // i ≠ none} ≃ M where
  toFun x := x.val.get (Option.isSome_iff_ne_none.mpr x.property)
  invFun i := ⟨some i, Option.some_ne_none i⟩
  left_inv := by
    rintro ⟨_ | i, hi⟩
    · exact (hi rfl).elim
    · rfl
  right_inv _ := rfl

private theorem pair (Kψ : PsiForgetFormula P) (B : TailCompatible Kψ F N)
    (H : TailForgetCompatible C) (s : StableArity g (Option S)) : Self F P tailStable s := by
  classical
  let i := (none : Option S)
  let l := tailMainStable s i
  have hv := GiventalTailSewing.section_pullback F N P Kψ B H s i i 1
  simp only [one_mul, tailPush_one F N, tailRestriction, tailExpression,
    GluingExpression.classValue, map_one, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    AlgEquiv.symm_apply_apply, map_neg, P.rename_psi, Equiv.optionSubtypeNe_symm_self] at hv
  have hp : P.psi 0 (Option Bool) tailStable none = 0 := C.eq_zero_of_dimension_lt
    0 _ tailStable 1 _ (P.psi_degree ..) (by norm_num [StableArity.dimension])
  have localSelf : Self F P l tailStable := by
    unfold Self
    simp only [hp, TensorProduct.tmul_zero, add_zero, ← TensorProduct.neg_tmul]
    exact hv
  exact swap F P s tailStable (transport F P l tailStable s tailStable
    (surviving S) (Equiv.refl _) localSelf)

/-- A rational component and its complement are interchangeable when both vertices
are rational; the raw pushforward keeps coefficient one under this swap. -/
private theorem swap_rational {A B W : Type} [Fintype A] [Fintype B] [Fintype W]
    (a : StableArity 0 (Option A)) (b : StableArity 0 (Option B)) (e : A ⊕ B ≃ W) :
    divisor F a b e = divisor F b a ((Equiv.sumComm B A).trans e) := by
  have hp := F.push_swap 0 0 B A b a (1 ⊗ₜ[K] 1)
  rw [TensorProduct.comm_tmul] at hp
  unfold divisor
  rw [hp, C.rename_trans, AlgEquiv.trans_apply]
  rfl

private def newLabel (A : Type) : PUnit ⊕ A ≃ Option A :=
  (Equiv.sumComm PUnit A).trans (Equiv.optionEquivSumPUnit A).symm

private def pairMarks : Bool ≃ Option PUnit where
  toFun b := if b then some PUnit.unit else none
  invFun := Option.isSome
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | ⟨⟩) <;> rfl

private theorem three : StableArity 0 (Option (Option PUnit)) := by norm_num [StableArity]

private theorem node_collision [DecidableEq T] (k : StableArity 0 (Option T)) :
    C.rename 0 _ _ k.option k.option (swapDoubleOption T)
      (divisor F three k (leftLabels (newLabel T))) = tailPush F k none 1 := by
  classical
  rw [rename_divisor, swap_rational, tailPush_divisor,
    ← divisor_reindex F k tailStable three pairMarks]
  apply divisor_eq
  rintro (_ | _) <;> rfl

private theorem cast_push {a b : ℕ} (q : a = b) {X Y : Type} [Fintype X] [Fintype Y]
    (s : StableArity a (Option X)) (t : StableArity 0 (Option Y)) :
    EvenGradedAlgebra.congr (congrArg (fun j ↦ C.H j (X ⊕ Y)) q)
      (F.push a 0 X Y s t (1 ⊗ₜ[K] 1)) =
      F.push b 0 X Y (q ▸ s) t (1 ⊗ₜ[K] 1) := by
  subst b
  rfl

private theorem outward {A M V : Type} [Fintype A] [Fintype M] [Fintype V]
    (k : StableArity 0 (Option A)) (l : StableArity g (Option M)) (a : A ⊕ M ≃ V)
    (hv : StableArity (0 + g) V) :
    C.rename (0 + g) _ V (k.separating l) hv a (F.push 0 g A M k l (1 ⊗ₜ[K] 1)) =
      divisor F ((Nat.zero_add g).symm ▸ l) k ((Equiv.sumComm M A).trans a) := by
  have hp := F.push_swap g 0 M A l k (1 ⊗ₜ[K] 1)
  rw [TensorProduct.comm_tmul] at hp
  have hh := cast_push F ((Nat.zero_add g).symm) l k
  rw [hh] at hp
  unfold divisor
  rw [hp, C.rename_trans, AlgEquiv.trans_apply]

private theorem other [DecidableEq T] (B : GluingForgetfulCompatibility F N)
    (Kψ : PsiForgetFormula P) (hK : TailCompatible Kψ F N) (H : TailForgetCompatible C)
    (k : StableArity 0 (Option T)) (s : StableArity g (Option S)) :
    GiventalTailSewing.leftRestriction k s C
      (C.rename (0 + g) _ _ (k.separating s.option) (k.separating s).option
        (optionSumEquivRight T S).symm (F.push 0 g T (Option S) k s.option (1 ⊗ₜ[K] 1))) =
      tailPush F k none 1 ⊗ₜ[K] (1 : C.H g (Option S)) := by
  let E := optionSumEquivLeft T S
  let e := (optionSumEquivRight T S).symm.trans E
  change Algebra.TensorProduct.map _ _ (C.separating 0 g (Option T) S k.option s
    (C.rename (0 + g) _ _ _ _ E (C.rename (0 + g) _ _ _ _ _ _))) = _
  rw [← AlgEquiv.trans_apply, ← C.rename_trans, outward]
  have hd : divisor F ((Nat.zero_add g).symm ▸ s.option) k ((Equiv.sumComm (Option S) T).trans e) =
      divisor F (ambientStable three s) k (ambientLabels (newLabel T) S) := by
    apply divisor_eq
    intro t
    rfl
  rw [hd, same_side F B P Kψ hK H three s k (newLabel T),
    Algebra.TensorProduct.map_tmul, map_one, AlgEquiv.toAlgHom_apply, node_collision]

private theorem more (B : GluingForgetfulCompatibility F N)
    (Kψ : PsiForgetFormula P) (hK : TailCompatible Kψ F N) (H : TailForgetCompatible C)
    (k : StableArity 0 (Option T)) (s : StableArity g (Option S)) (old : Self F P k s) :
    Self F P k.option s := by
  classical
  let E := optionSumEquivLeft T S
  let σ := C.rename 0 _ _ k.option k.option (swapDoubleOption T)
  have ff (z : C.H (0 + g) (T ⊕ S)) : GiventalTailSewing.leftRestriction k s C
      (C.forget (0 + g) _ (k.separating s) z) =
      Algebra.TensorProduct.map (C.forget 0 _ k) (AlgHom.id K _) (C.separating 0 g T S k s z) :=
    (DFunLike.congr_fun (C.forget_separating_left 0 g T S k s) z).symm
  have lift (z : C.H (0 + g) (Option T ⊕ S)) : GiventalTailSewing.leftRestriction k s C
      (C.rename (0 + g) _ _ (k.option.separating s) (k.separating s).option E.symm z) =
      Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id K (C.H g (Option S)))
        (C.separating 0 g (Option T) S k.option s z) := by
    change Algebra.TensorProduct.map _ _ (C.separating _ _ _ _ _ _
      (C.rename _ _ _ _ _ E (C.rename _ _ _ _ _ E.symm z))) = _
    rw [← AlgEquiv.trans_apply, ← C.rename_trans, Equiv.symm_trans_self, C.rename_refl]
    rfl
  have hb := B.separating 0 g T S k s 1 1
  simp only [map_one] at hb
  have he := congrArg (GiventalTailSewing.leftRestriction k s C) hb
  rw [ff, old, map_neg, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    map_one, map_one, AlgHom.id_apply, forget_psi_eq F N P Kψ hK, TensorProduct.sub_tmul,
    map_add, lift, other F P B Kψ hK H k s] at he
  unfold Self
  let rid : C.H g (Option S) ≃ₐ[K] C.H g (Option S) := AlgEquiv.refl
  apply (Algebra.TensorProduct.congr σ rid).injective
  simp only [Algebra.TensorProduct.congr_apply, rid, AlgEquiv.refl_toAlgHom, map_neg, map_add,
    Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, AlgEquiv.toAlgHom_apply]
  have hn : σ (P.psi 0 _ k.option none) = P.psi 0 _ k.option (some none) := by
    change C.rename 0 _ _ _ _ _ _ = _
    rw [P.rename_psi]
    rfl
  rw [hn]
  linear_combination -he

/-- The self-restriction of an arbitrary labelled rational-tail divisor is
the negative sum of its two attaching cotangent classes. The chosen order
places the rational component first. -/
theorem self_pullback (B : GluingForgetfulCompatibility F N)
    (Kψ : PsiForgetFormula P) (hK : TailCompatible Kψ F N) (H : TailForgetCompatible C)
    (k : StableArity 0 (Option T)) (s : StableArity g (Option S)) :
    C.separating 0 g T S k s (F.push 0 g T S k s (1 ⊗ₜ[K] 1)) =
      -(P.psi 0 _ k none ⊗ₜ[K] (1 : C.H g (Option S)) +
        (1 : C.H 0 (Option T)) ⊗ₜ[K] P.psi g _ s none) := by
  classical
  change Self F P k s
  generalize hc : Fintype.card T = n
  induction n using Nat.strong_induction_on generalizing T with
  | h n ih =>
    have two : 2 ≤ Fintype.card T := by
      simp only [StableArity, Nat.mul_zero, zero_add, Fintype.card_option] at k
      omega
    by_cases small : n = 2
    · exact transport F P tailStable s k s
        (Fintype.equivOfCardEq (by rw [Fintype.card_bool, hc, small])) (Equiv.refl _)
        (pair F P Kψ hK H s)
    · obtain ⟨t⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card T by omega)
      let T' := {a : T // a ≠ t}
      let e : Option T' ≃ T := Equiv.optionSubtypeNe t
      have card : Fintype.card T' + 1 = n := by
        simpa only [Fintype.card_option, hc] using Fintype.card_congr e
      have k' : StableArity 0 (Option T') := by
        simp only [StableArity, Nat.mul_zero, zero_add, Fintype.card_option]
        omega
      exact transport F P k'.option s k s e (Equiv.refl _) (more F P B Kψ hK H k' s
        (ih _ (by omega) k' rfl))

/-- Self-restriction in the main-component-first convention used for rational
tail strata. The two labelled flags determine the negative normal class. -/
theorem self_pullback_right (B : GluingForgetfulCompatibility F N)
    (Kψ : PsiForgetFormula P) (hK : TailCompatible Kψ F N) (H : TailForgetCompatible C)
    (s : StableArity g (Option S)) (k : StableArity 0 (Option T)) :
    C.separating g 0 S T s k (F.push g 0 S T s k (1 ⊗ₜ[K] 1)) =
      -(P.psi g _ s none ⊗ₜ[K] (1 : C.H 0 (Option T)) +
        (1 : C.H g (Option S)) ⊗ₜ[K] P.psi 0 _ k none) :=
  swap F P k s (self_pullback F P B Kψ hK H k s)

/-- Intersecting the divisor with any class pushed from its normalization
inserts the normal class against that source decoration. -/
theorem mul_decorated_push (B : GluingForgetfulCompatibility F N)
    (Kψ : PsiForgetFormula P) (hK : TailCompatible Kψ F N) (H : TailForgetCompatible C)
    (s : StableArity g (Option S)) (k : StableArity 0 (Option T))
    (z : C.H g (Option S) ⊗[K] C.H 0 (Option T)) :
    F.push g 0 S T s k (1 ⊗ₜ[K] 1) * F.push g 0 S T s k z =
      F.push g 0 S T s k
        (-(P.psi g _ s none ⊗ₜ[K] (1 : C.H 0 (Option T)) +
          (1 : C.H g (Option S)) ⊗ₜ[K] P.psi 0 _ k none) * z) := by
  rw [← F.projection_formula, self_pullback_right F P B Kψ hK H]

/-- The self-pullback of the rational-tail term in the packet's graph sum uses
the same original automorphism-normalized coefficient and the geometric normal. -/
theorem bridge_term {A W ι : Type*} [CommRing A] [Algebra ℚ A] [Fintype ι] {n : ℕ}
    (J : GiventalGraphAction.Factors n A ι W) (out : A → K) (a : S ⊕ T → W)
    (B : GluingForgetfulCompatibility F N) (Kψ : PsiForgetFormula P) (hK : TailCompatible Kψ F N)
    (H : TailForgetCompatible C) (Z : ∀ p A, [Fintype A] → StrataRealization C p A)
    (s : StableArity g (Option S)) (k : StableArity 0 (Option T))
    (hz : (GiventalNodeFactorization.bridge s k).Compatible Z F N) :
    let t := (GiventalNodeFactorization.bridge s k).stratum
    let w := out (J.stratumCoefficient t a)
    C.separating g 0 S T s k (w • (Z g (S ⊕ T)).map (StrataModule.basis t)) =
      w • (-(P.psi g _ s none ⊗ₜ[K] (1 : C.H 0 (Option T)) +
        (1 : C.H g (Option S)) ⊗ₜ[K] P.psi 0 _ k none)) := by
  dsimp only
  rw [map_smul]
  exact congrArg (_ • ·) ((congrArg (C.separating g 0 S T s k)
    (GluingExpression.map_stratum_eq_classValue Z F N _ hz)).trans
    (self_pullback_right F P B Kψ hK H s k))

end AxiomaticGW.GKM.GiventalRationalTailNormal
