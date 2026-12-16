/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNonseparatingDivisors

/-! # Nonseparating pullback of rational-tail divisors

The two node branches stay on the main component of every transverse
rational tail. The occurrence with a new marking on the tail is the
forgetful pullback of the old divisor minus the occurrence on the main
component. This gives induction on the number of tail markings. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalRationalTailRestriction
open scoped TensorProduct
open GiventalNonseparatingDivisors PsiBoundaryExpansion
variable {R : Type*} [CommRing R] [Algebra ℚ R] {C : StableCurveCohomology R}
  {I : StableCurveIntegration C} (F : SeparatingPushforward C I)
  {N : NonseparatingPushforward C I} {g : ℕ}
  {M T S : Type} [Fintype M] [Fintype T] [Fintype S]

/-- The raw separating divisor with the rational vertex on the right and with
the stipulated labelling in the target. -/
def divisor (h : StableArity g (Option M)) (k : StableArity 0 (Option T)) (e : M ⊕ T ≃ S) :
    C.H g S :=
  C.rename g _ _ (h.separating k) ((StableArity.equiv e).mp (h.separating k)) e
    (F.push g 0 M T h k (1 ⊗ₜ[R] 1))

/-- Place the additional label on the main component. -/
def leftLabels (e : M ⊕ T ≃ S) : Option M ⊕ T ≃ Option S :=
  (optionSumEquivLeft M T).symm.trans e.optionCongr

/-- Place the additional label on the rational component. -/
def rightLabels (e : M ⊕ T ≃ S) : M ⊕ Option T ≃ Option S :=
  (optionSumEquivRight M T).symm.trans e.optionCongr

/-- Both newly cut branches belong to the main component. -/
abbrev cutLabels (e : M ⊕ T ≃ S) := leftLabels (leftLabels e)

/-- Transport the entire raw divisor along a relabelling. -/
theorem rename_divisor {V : Type} [Fintype V]
    (h : StableArity g (Option M)) (k : StableArity 0 (Option T))
    (e : M ⊕ T ≃ S) (a : S ≃ V) (hs : StableArity g S) (hv : StableArity g V) :
    C.rename g _ _ hs hv a (divisor F h k e) = divisor F h k (e.trans a) := by
  unfold divisor
  rw [C.rename_trans, AlgEquiv.trans_apply]

/-- The fibres of the tail labels determine the raw divisor. This also removes an
arbitrary numbering of the main component's remaining marks. -/
theorem divisor_eq {M' : Type} [Fintype M']
    (h : StableArity g (Option M)) (h' : StableArity g (Option M'))
    (k : StableArity 0 (Option T)) (e : M ⊕ T ≃ S) (e' : M' ⊕ T ≃ S)
    (he : ∀ t, e (.inr t) = e' (.inr t)) :
    divisor F h k e = divisor F h' k e' := by
  let a := e.trans e'.symm
  have hr (t : T) : a (.inr t) = .inr t := by
    change e'.symm (e (.inr t)) = _
    rw [he, Equiv.symm_apply_apply]
  have hl (x : M) : ∃ y : M', a (.inl x) = .inl y := by
    cases hx : a (.inl x) with
    | inl y => exact ⟨y, rfl⟩
    | inr t => cases a.injective (hx.trans (hr t).symm)
  choose f hf using hl
  have hbij : Function.Bijective f := by
    constructor
    · intro x y eq
      exact Sum.inl.inj (a.injective ((hf x).trans ((congrArg Sum.inl eq).trans (hf y).symm)))
    · intro y
      obtain ⟨x, hx⟩ := a.surjective (.inl y)
      rcases x with x | t
      · exact ⟨x, Sum.inl.inj ((hf x).symm.trans hx)⟩
      · rw [hr] at hx
        cases hx
  let m := Equiv.ofBijective f hbij
  have heq : e = (m.sumCongr (Equiv.refl T)).trans e' := by
    ext x
    apply e'.symm.injective
    rcases x with x | t
    · simpa only [m, a, Equiv.ofBijective_apply, Equiv.trans_apply, Equiv.symm_apply_apply,
        Equiv.sumCongr_apply, Sum.map_inl] using hf x
    · simpa only [a, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
        Sum.map_inr, Equiv.refl_apply] using hr t
  have hp := F.push_rename g 0 M T M' T h k h' k m (Equiv.refl T) (1 ⊗ₜ[R] 1)
  simp only [TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply, map_one] at hp
  unfold divisor
  rw [heq, C.rename_trans g _ _ _ _ (h'.separating k), AlgEquiv.trans_apply]
  exact congrArg (C.rename g _ _ (h'.separating k) _ e') hp.symm

/-- A new mark lies on the main or rational component. Each contributes one raw pushforward. -/
theorem forget_divisor (B : GluingForgetfulCompatibility F N)
    (h : StableArity g (Option M)) (k : StableArity 0 (Option T)) (e : M ⊕ T ≃ S)
    (hs : StableArity g S) :
    C.forget g S hs (divisor F h k e) =
      divisor F h.option k (leftLabels e) + divisor F h k.option (rightLabels e) := by
  have hn := DFunLike.congr_fun (C.forget_natural g _ _ (h.separating k) hs e)
    (F.push g 0 M T h k (1 ⊗ₜ[R] 1))
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hn
  unfold divisor
  have hb := B.separating g 0 M T h k 1 1
  simp only [Nat.add_zero, map_one] at hb
  rw [hn, hb]
  rw [map_add]
  congr 1 <;> rw [← AlgEquiv.trans_apply, ← C.rename_trans] <;> rfl

private def Restricts (h : StableArity (g + 1) (Option M)) (k : StableArity 0 (Option T))
    (e : M ⊕ T ≃ S) : Prop :=
  C.nonseparating g S ((StableArity.equiv e).mp (h.separating k)) (divisor F h k e) =
    divisor F (StableArity.double_option_iff.mpr h) k (cutLabels e)

private theorem restricts_relabel {V : Type} [Fintype V]
    {h : StableArity (g + 1) (Option M)} {k : StableArity 0 (Option T)}
    {e : M ⊕ T ≃ S} (H : Restricts F h k e) (e' : M ⊕ T ≃ V) :
    Restricts F h k e' := by
  let a := e.symm.trans e'
  let hs := (StableArity.equiv e).mp (h.separating k)
  let hv := (StableArity.equiv e').mp (h.separating k)
  have ha : e.trans a = e' := by ext x; simp only [a, Equiv.trans_apply, Equiv.symm_apply_apply]
  have hh := DFunLike.congr_fun (C.nonseparating_natural g S V hs hv a) (divisor F h k e)
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hh
  rw [rename_divisor F, ha, H, rename_divisor F] at hh
  apply hh.trans
  apply divisor_eq F
  intro t
  change some (some (e' (e.symm (e (.inr t))))) = some (some (e' (.inr t)))
  rw [Equiv.symm_apply_apply]

/-- Retain the main labels and send the two rational markings to the added labels. -/
def pairLabels (A : Type) : A ⊕ Bool ≃ Option (Option A) where
  toFun
    | .inl x => some (some x)
    | .inr false => some none
    | .inr true => none
  invFun
    | some (some x) => .inl x
    | some none => .inr false
    | none => .inr true
  left_inv := by rintro (x | (_ | _)) <;> rfl
  right_inv := by rintro (_ | (_ | x)) <;> rfl

/-- The section carrying a colliding pair is the raw two-mark rational-tail divisor. -/
theorem tailPush_divisor {l : ℕ} {A : Type} [Fintype A] [DecidableEq A]
    (h : StableArity l A) (s : A) :
    tailPush F h s 1 = divisor F (tailMainStable h s) tailStable (tailLabels s) := by
  simp only [divisor, tailPush, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    LinearMap.flip_apply, TensorProduct.mk_apply, map_one]

private theorem restricts_pair (P : PsiClasses C) (K : PsiForgetFormula P)
    (hK : TailCompatible K F N) (h : StableArity (g + 1) (Option M)) :
    Restricts F h tailStable (pairLabels M) := by
  classical
  have ht : divisor F h tailStable (pairLabels M) = tailPush F h (none : Option M) 1 := by
    rw [tailPush_divisor]
    apply divisor_eq F
    rintro (_ | _) <;> rfl
  unfold Restricts
  apply (C.rename g _ _ (StableArity.double_option_iff.mpr h.option)
    (StableArity.double_option_iff.mpr h).option (forgetNonseparatingEquiv (Option M))).injective
  rw [ht]
  change markedPull C h _ = _
  rw [markedPull_tail_one P K hK, tailPush_divisor, rename_divisor]
  apply divisor_eq F
  rintro (_ | _) <;> rfl

private theorem restricts_more (B : GluingForgetfulCompatibility F N)
    (h : StableArity (g + 1) (Option M)) (k : StableArity 0 (Option T)) (e : M ⊕ T ≃ S)
    (ht : Restricts F h k e) (hl : Restricts F h.option k (leftLabels e)) :
    Restricts F h k.option (rightLabels e) := by
  let hs := (StableArity.equiv e).mp (h.separating k)
  let hm := StableArity.double_option_iff.mpr h
  let hc := StableArity.double_option_iff.mpr hs
  have he := congrArg (markedPull C hs) (forget_divisor F B h k e hs)
  rw [markedPull_forget, ht, forget_divisor F B hm k (cutLabels e) hc, map_add] at he
  have left : markedPull C hs (divisor F h.option k (leftLabels e)) =
      divisor F hm.option k (leftLabels (cutLabels e)) := by
    change C.rename g _ _ _ _ _ (C.nonseparating g _ _ _) = _
    rw [hl, rename_divisor]
    apply divisor_eq F
    intro t
    rfl
  rw [left] at he
  have right := (add_left_cancel he).symm
  unfold Restricts
  apply (C.rename g _ _ (StableArity.double_option_iff.mpr hs.option) hc.option
    (forgetNonseparatingEquiv S)).injective
  change markedPull C hs _ = _
  rw [rename_divisor, right]
  apply divisor_eq F
  rintro (_ | t) <;> rfl

/-- Renumbering the rational markings preserves the labelled divisor. -/
theorem divisor_reindex {T' : Type} [Fintype T']
    (h : StableArity g (Option M)) (k : StableArity 0 (Option T))
    (k' : StableArity 0 (Option T')) (r : T ≃ T') (e : M ⊕ T' ≃ S) :
    divisor F h k (((Equiv.refl M).sumCongr r).trans e) = divisor F h k' e := by
  have hp := F.push_rename g 0 M T M T' h k h k' (Equiv.refl M) r (1 ⊗ₜ[R] 1)
  simp only [TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply, map_one] at hp
  unfold divisor
  rw [C.rename_trans g _ _ _ _ (h.separating k'), AlgEquiv.trans_apply]
  exact congrArg (C.rename g _ _ (h.separating k') _ e) hp.symm

private theorem restricts_reindex {T' V : Type} [Fintype T'] [Fintype V]
    {h : StableArity (g + 1) (Option M)} {k : StableArity 0 (Option T)} {e : M ⊕ T ≃ S}
    (H : Restricts F h k e) (r : T ≃ T') (k' : StableArity 0 (Option T')) (e' : M ⊕ T' ≃ V) :
    Restricts F h k' e' := by
  let a := ((Equiv.refl M).sumCongr r).trans e'
  have hh := restricts_relabel F H a
  unfold Restricts at hh ⊢
  rw [← divisor_reindex F h k k' r e']
  apply hh.trans
  rw [← divisor_reindex F _ k k' r (cutLabels e')]
  apply divisor_eq F
  intro t
  rfl

/-- The ordered nonseparating pullback of a separating divisor with a rational
tail is the same rational tail on the normalization. The tail may carry any
stable number of labelled markings. Both cut flags lie on its complement, and
the raw transverse multiplicity is one. -/
theorem nonseparating_divisor (B : GluingForgetfulCompatibility F N)
    (P : PsiClasses C) (K : PsiForgetFormula P) (hK : TailCompatible K F N)
    (h : StableArity (g + 1) (Option M)) (k : StableArity 0 (Option T)) (e : M ⊕ T ≃ S) :
    C.nonseparating g S ((StableArity.equiv e).mp (h.separating k)) (divisor F h k e) =
      divisor F (StableArity.double_option_iff.mpr h) k (cutLabels e) := by
  classical
  change Restricts F h k e
  generalize hc : Fintype.card T = n
  induction n using Nat.strong_induction_on generalizing T M S with
  | h n ih =>
    have two : 2 ≤ Fintype.card T := by
      simp only [StableArity, Nat.mul_zero, zero_add, Fintype.card_option] at k
      omega
    by_cases small : n = 2
    · let r : Bool ≃ T := Fintype.equivOfCardEq (by rw [hc, small, Fintype.card_bool])
      exact restricts_reindex F (restricts_pair F P K hK h) r k e
    · obtain ⟨t⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card T by omega)
      let T' := {u : T // u ≠ t}
      let r : Option T' ≃ T := Equiv.optionSubtypeNe t
      have card : Fintype.card T' + 1 = n := by
        simpa only [Fintype.card_option, hc] using Fintype.card_congr r
      have k' : StableArity 0 (Option T') := by
        simp only [StableArity, Nat.mul_zero, zero_add, Fintype.card_option]
        omega
      let base := Equiv.refl (M ⊕ T')
      have h₀ : Restricts F h k' base := ih _ (by omega) h k' base rfl
      have h₁ : Restricts F h.option k' (leftLabels base) := ih _ (by omega) h.option k' _ rfl
      exact restricts_reindex F (restricts_more F B h k' base h₀ h₁) r k e

/-- The weighted term of the graph sum restricts to the realized cut bridge with
its original coefficient. The output map can extract a full curve class after
the complete finite-Novikov product. Compatibility is needed only on these two
explicit gluing expressions. -/
theorem bridge_term {A ι W : Type*} [CommRing A] [Algebra ℚ A] [Fintype ι] {n : ℕ}
    (J : GiventalGraphAction.Factors n A ι W) (out : A → R) (a : S → W)
    (B : GluingForgetfulCompatibility F N) (P : PsiClasses C) (K : PsiForgetFormula P)
    (hK : TailCompatible K F N)
    (Z : ∀ l U, [Fintype U] → StrataRealization C l U)
    (h : StableArity (g + 1) (Option M)) (k : StableArity 0 (Option T)) (e : M ⊕ T ≃ S)
    (ht : ((GiventalNodeFactorization.bridge h k).relabel e).Compatible Z F N)
    (hs : ((GiventalNodeFactorization.bridge (StableArity.double_option_iff.mpr h) k).relabel
      (cutLabels e)).Compatible Z F N) :
    let top := ((GiventalNodeFactorization.bridge h k).relabel e).stratum
    let cut := ((GiventalNodeFactorization.bridge (StableArity.double_option_iff.mpr h) k).relabel
      (cutLabels e)).stratum
    let w := out (J.stratumCoefficient top a)
    C.nonseparating g S ((StableArity.equiv e).mp (h.separating k))
      (w • (Z (g + 1) S).map (StrataModule.basis top)) =
      w • (Z g (Option (Option S))).map (StrataModule.basis cut) := by
  dsimp only
  rw [map_smul, GluingExpression.map_stratum_eq_classValue Z F N _ ht]
  apply congrArg (_ • ·)
  exact (nonseparating_divisor F B P K hK h k e).trans
    (GluingExpression.map_stratum_eq_classValue Z F N _ hs).symm

end AxiomaticGW.GKM.GiventalRationalTailRestriction

