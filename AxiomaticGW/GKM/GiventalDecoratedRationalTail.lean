/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.CohFT.PsiGluing
public import AxiomaticGW.Tautological.DecoratedGluingRealization
public import AxiomaticGW.GKM.GiventalRationalTailNormal

/-! # Decorated rational tails on an ordered nonseparating normalization

The main vertex may carry a class on its own moduli space, including a cotangent
class at the attachment. Universal-curve base change propagates this decoration
as new labelled markings are placed on the rational tail. External cotangent powers
are transported by projection. The two attaching cotangent lines sum to the negative
normal class, which also determines every power at the rational attachment.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalDecoratedRationalTail
open scoped TensorProduct
open GiventalNonseparatingDivisors GiventalRationalTailRestriction PsiBoundaryExpansion
variable {R : Type*} [CommRing R] [Algebra ℚ R] {C : StableCurveCohomology R}
  {I : StableCurveIntegration C} (F : SeparatingPushforward C I)
  {N : NonseparatingPushforward C I} {g : ℕ}
  {M T S : Type} [Fintype M] [Fintype T] [Fintype S]

/-- Raw labelled attachment of two independently decorated components. -/
def raw (h : StableArity g (Option M)) (k : StableArity 0 (Option T)) (e : M ⊕ T ≃ S)
    (x : C.H g (Option M)) (y : C.H 0 (Option T)) : C.H g S :=
  C.rename g _ _ (h.separating k) ((StableArity.equiv e).mp (h.separating k)) e
    (F.push g 0 M T h k (x ⊗ₜ[R] y))

private theorem rename_raw {V : Type} [Fintype V]
    (h : StableArity g (Option M)) (k : StableArity 0 (Option T))
    (e : M ⊕ T ≃ S) (a : S ≃ V) (hs : StableArity g S) (hv : StableArity g V)
    (x : C.H g (Option M)) (y : C.H 0 (Option T)) :
    C.rename g _ _ hs hv a (raw F h k e x y) = raw F h k (e.trans a) x y := by
  unfold raw
  rw [C.rename_trans, AlgEquiv.trans_apply]

private theorem raw_reindex {M' T' : Type} [Fintype M'] [Fintype T']
    (h : StableArity g (Option M)) (k : StableArity 0 (Option T))
    (h' : StableArity g (Option M')) (k' : StableArity 0 (Option T'))
    (m : M ≃ M') (r : T ≃ T') (e : M' ⊕ T' ≃ S)
    (x : C.H g (Option M)) (y : C.H 0 (Option T)) :
    raw F h k ((m.sumCongr r).trans e) x y = raw F h' k' e
      (C.rename g _ _ h h' m.optionCongr x) (C.rename 0 _ _ k k' r.optionCongr y) := by
  have eq := F.push_rename g 0 M T M' T' h k h' k' m r (x ⊗ₜ[R] y)
  simp only [TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply] at eq
  unfold raw
  rw [C.rename_trans g _ _ _ _ (h'.separating k'), AlgEquiv.trans_apply]
  exact congrArg (C.rename g _ _ (h'.separating k') _ e) eq.symm

/-- Normalize the main vertex and restore its attaching flag to the first label.
The ordered handle flags follow it. -/
def normalizeMain (C : StableCurveCohomology R) (h : StableArity (g + 1) (Option M)) :
    C.H (g + 1) (Option M) →ₐ[R] C.H g (Option (Option (Option M))) :=
  (C.rename g _ _ (StableArity.double_option_iff.mpr h)
    (StableArity.double_option_iff.mpr h) (forgetNonseparatingEquiv M)).toAlgHom.comp
      (C.nonseparating g (Option M) h)

private def addMain (C : StableCurveCohomology R) (h : StableArity g (Option M)) :
    C.H g (Option M) →ₐ[R] C.H g (Option (Option M)) :=
  (C.rename g _ _ h.option h.option (swapDoubleOption M)).toAlgHom.comp
    (C.forget g (Option M) h)

private theorem forget_raw (B : GluingForgetfulCompatibility F N)
    (h : StableArity g (Option M)) (k : StableArity 0 (Option T)) (e : M ⊕ T ≃ S)
    (hs : StableArity g S) (x : C.H g (Option M)) :
    C.forget g S hs (raw F h k e x 1) = raw F h.option k (leftLabels e) (addMain C h x) 1 +
      raw F h k.option (rightLabels e) x 1 := by
  have hn := DFunLike.congr_fun (C.forget_natural g _ _ (h.separating k) hs e)
    (F.push g 0 M T h k (x ⊗ₜ[R] 1))
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hn
  have hb := B.separating g 0 M T h k x 1
  simp only [Nat.add_zero, map_one] at hb
  unfold raw
  rw [hn, hb, map_add]
  congr 1 <;> rw [← AlgEquiv.trans_apply, ← C.rename_trans] <;> rfl

private theorem normalize_addMain (h : StableArity (g + 1) (Option M))
    (x : C.H (g + 1) (Option M)) :
    C.rename g _ _ (StableArity.double_option_iff.mpr h.option)
      (StableArity.double_option_iff.mpr h).option (forgetNonseparatingEquiv M).optionCongr
      (normalizeMain C h.option (addMain C h x)) =
      addMain C (StableArity.double_option_iff.mpr h) (normalizeMain C h x) := by
  let hm := StableArity.double_option_iff.mpr h
  have hn := DFunLike.congr_fun (C.nonseparating_natural g _ _ h.option h.option
    (swapDoubleOption M)) (C.forget (g + 1) _ h x)
  have hf := DFunLike.congr_fun (C.forget_natural g _ _ hm hm (forgetNonseparatingEquiv M))
    (C.nonseparating g _ h x)
  have hc := DFunLike.congr_fun (C.forget_nonseparating g (Option M) h) x
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hn hf hc
  simp only [normalizeMain, addMain, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
  rw [hn, hf, hc]
  repeat rw [← AlgEquiv.trans_apply, ← C.rename_trans]
  congr 2
  ext v
  rcases v with _ | (_ | (_ | (_ | x))) <;> rfl

private def Restricts (h : StableArity (g + 1) (Option M)) (k : StableArity 0 (Option T))
    (e : M ⊕ T ≃ S) : Prop :=
  ∀ x : C.H (g + 1) (Option M),
    C.nonseparating g S ((StableArity.equiv e).mp (h.separating k)) (raw F h k e x 1) =
      raw F (StableArity.double_option_iff.mpr h) k (cutLabels e) (normalizeMain C h x) 1

private theorem restricts_relabel {V : Type} [Fintype V]
    {h : StableArity (g + 1) (Option M)} {k : StableArity 0 (Option T)}
    {e : M ⊕ T ≃ S} (H : Restricts F h k e) (e' : M ⊕ T ≃ V) : Restricts F h k e' := by
  intro x
  let a := e.symm.trans e'
  let hs := (StableArity.equiv e).mp (h.separating k)
  let hv := (StableArity.equiv e').mp (h.separating k)
  have ha : e.trans a = e' := by ext v; simp only [a, Equiv.trans_apply, Equiv.symm_apply_apply]
  have hh := DFunLike.congr_fun (C.nonseparating_natural g S V hs hv a) (raw F h k e x 1)
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hh
  rw [rename_raw F, ha, H x, rename_raw F] at hh
  apply hh.trans
  congr 1
  ext v : 1
  rcases v with (_ | (_ | m)) | t
  · rfl
  · rfl
  · change some (some (e' (e.symm (e (.inl m))))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · change some (some (e' (e.symm (e (.inr t))))) = _
    rw [Equiv.symm_apply_apply]
    rfl

private def remaining (M : Type) : M ≃ {u : Option M // u ≠ none} where
  toFun m := ⟨some m, Option.some_ne_none m⟩
  invFun
    | ⟨some m, _⟩ => m
  left_inv _ := rfl
  right_inv := by
    rintro ⟨(_ | m), h⟩
    · exact (h rfl).elim
    · rfl

private def cutRemaining (M : Type) :
    Option (Option M) ≃ {u : Option (Option (Option M)) // u ≠ some (some none)} where
  toFun
    | none => ⟨none, nofun⟩
    | some none => ⟨some none, by
        simp only [ne_eq, Option.some.injEq, reduceCtorEq, not_false_eq_true]⟩
    | some (some m) => ⟨some (some (some m)), by simp only [ne_eq, Option.some.injEq,
        reduceCtorEq, not_false_eq_true]⟩
  invFun
    | ⟨none, _⟩ => none
    | ⟨some none, _⟩ => some none
    | ⟨some (some (some m)), _⟩ => some (some m)
  left_inv := by rintro (_ | (_ | m)) <;> rfl
  right_inv := by rintro ⟨(_ | (_ | (_ | m))), h⟩ <;> first | exact (h rfl).elim | rfl

private theorem tail_eq_raw {A : Type} [Fintype A] [DecidableEq A]
    (h : StableArity g A) (s : A) (x : C.H g A) :
    tailPush F h s x = raw F (tailMainStable h s) tailStable (tailLabels s)
      (C.rename g _ _ h (tailMainStable h s) (Equiv.optionSubtypeNe s).symm x) 1 := rfl

private theorem restricts_pair (P : PsiClasses C) (K : PsiForgetFormula P)
    (hK : TailCompatible K F N) (H : TailForgetCompatible C)
    (h : StableArity (g + 1) (Option M)) : Restricts F h tailStable (pairLabels M) := by
  classical
  intro x
  let s : Option M := none
  let t : Option (Option (Option M)) := some (some s)
  have a : pairLabels M = (((remaining M).sumCongr (Equiv.refl Bool)).trans (tailLabels s)) := by
    ext v : 1
    rcases v with m | (_ | _) <;> rfl
  have ma : (remaining M).optionCongr = (Equiv.optionSubtypeNe s).symm := by
    ext v : 1
    rcases v with _ | m
    · exact (Equiv.optionSubtypeNe_symm_self s).symm
    · exact (Equiv.optionSubtypeNe_symm_of_ne (Option.some_ne_none m)).symm
  have b : (cutLabels (pairLabels M)).trans (forgetNonseparatingEquiv (Option M)) =
      ((cutRemaining M).sumCongr (Equiv.refl Bool)).trans (tailLabels t) := by
    ext v : 1
    rcases v with (_ | (_ | m)) | (_ | _) <;> rfl
  have mb : (forgetNonseparatingEquiv M).trans (cutRemaining M).optionCongr =
      (Equiv.optionSubtypeNe t).symm := by
    ext v : 1
    rcases v with _ | (_ | (_ | m))
    · exact (Equiv.optionSubtypeNe_symm_of_ne (show none ≠ t by simp only [t, ne_eq,
        reduceCtorEq, not_false_eq_true])).symm
    · exact (Equiv.optionSubtypeNe_symm_of_ne (show some none ≠ t by simp only [t, ne_eq,
        Option.some.injEq, reduceCtorEq, not_false_eq_true])).symm
    · exact (Equiv.optionSubtypeNe_symm_self t).symm
    · exact (Equiv.optionSubtypeNe_symm_of_ne (show some (some (some m)) ≠ t by
        simp only [t, s, ne_eq, Option.some.injEq, reduceCtorEq, not_false_eq_true])).symm
  have ht : raw F h tailStable (pairLabels M) x 1 = tailPush F h s x := by
    rw [a, raw_reindex F h tailStable (tailMainStable h s) tailStable, ma, map_one, tail_eq_raw]
  apply (C.rename g _ _ (StableArity.double_option_iff.mpr h.option)
    (StableArity.double_option_iff.mpr h).option (forgetNonseparatingEquiv (Option M))).injective
  rw [ht]
  change markedPull C h _ = _
  rw [markedPull_tail P K hK H, tail_eq_raw, rename_raw, b,
    raw_reindex F _ tailStable (tailMainStable (StableArity.double_option_iff.mpr h) t) tailStable,
    map_one]
  simp only [normalizeMain, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
  rw [← AlgEquiv.trans_apply, ← C.rename_trans, mb]

private theorem restricts_more (B : GluingForgetfulCompatibility F N)
    (h : StableArity (g + 1) (Option M)) (k : StableArity 0 (Option T)) (e : M ⊕ T ≃ S)
    (ht : Restricts F h k e) (hl : Restricts F h.option k (leftLabels e)) :
    Restricts F h k.option (rightLabels e) := by
  intro x
  let hs := (StableArity.equiv e).mp (h.separating k)
  let hm := StableArity.double_option_iff.mpr h
  let hc := StableArity.double_option_iff.mpr hs
  have he := congrArg (markedPull C hs) (forget_raw F B h k e hs x)
  rw [markedPull_forget, ht x, forget_raw F B hm k (cutLabels e) hc, map_add] at he
  have a : (cutLabels (leftLabels e)).trans (forgetNonseparatingEquiv S) =
      ((forgetNonseparatingEquiv M).sumCongr (Equiv.refl T)).trans
        (leftLabels (cutLabels e)) := by
    ext v : 1
    rcases v with (_ | (_ | (_ | m))) | t <;> rfl
  have left : markedPull C hs (raw F h.option k (leftLabels e) (addMain C h x) 1) =
      raw F hm.option k (leftLabels (cutLabels e)) (addMain C hm (normalizeMain C h x)) 1 := by
    change C.rename g _ _ _ _ _ (C.nonseparating g _ _ _) = _
    rw [hl, rename_raw, a, raw_reindex F _ k hm.option k, map_one, normalize_addMain]
  rw [left] at he
  have right := (add_left_cancel he).symm
  apply (C.rename g _ _ (StableArity.double_option_iff.mpr hs.option) hc.option
    (forgetNonseparatingEquiv S)).injective
  change markedPull C hs _ = _
  rw [rename_raw, right]
  congr 1
  ext v : 1
  rcases v with (_ | (_ | m)) | (_ | t) <;> rfl

private theorem raw_tail_reindex {T' : Type} [Fintype T']
    (h : StableArity g (Option M)) (k : StableArity 0 (Option T)) (k' : StableArity 0 (Option T'))
    (r : T ≃ T') (e : M ⊕ T' ≃ S) (x : C.H g (Option M)) :
    raw F h k (((Equiv.refl M).sumCongr r).trans e) x 1 = raw F h k' e x 1 := by
  have eq : (Equiv.refl M).optionCongr = Equiv.refl (Option M) := by ext v : 1; cases v <;> rfl
  rw [raw_reindex F h k h k', eq, C.rename_refl, map_one]
  rfl

private theorem restricts_reindex {T' V : Type} [Fintype T'] [Fintype V]
    {h : StableArity (g + 1) (Option M)} {k : StableArity 0 (Option T)} {e : M ⊕ T ≃ S}
    (H : Restricts F h k e) (r : T ≃ T') (k' : StableArity 0 (Option T')) (e' : M ⊕ T' ≃ V) :
    Restricts F h k' e' := by
  let a := ((Equiv.refl M).sumCongr r).trans e'
  have hh := restricts_relabel F H a
  intro x
  rw [← raw_tail_reindex F h k k' r e' x]
  apply (hh x).trans
  rw [← raw_tail_reindex F _ k k' r (cutLabels e')]
  congr 1
  ext v : 1
  rcases v with (_ | (_ | m)) | t <;> rfl

/-- Pulling a raw rational tail back to the ordered nonseparating normalization
retains the entire main-vertex insertion through its own handle pullback.
The tail has arbitrary stable arity and the transverse coefficient is one. -/
theorem nonseparating_main (B : GluingForgetfulCompatibility F N)
    (P : PsiClasses C) (K : PsiForgetFormula P) (hK : TailCompatible K F N)
    (H : TailForgetCompatible C) (h : StableArity (g + 1) (Option M))
    (k : StableArity 0 (Option T)) (e : M ⊕ T ≃ S) (x : C.H (g + 1) (Option M)) :
    C.nonseparating g S ((StableArity.equiv e).mp (h.separating k)) (raw F h k e x 1) =
      raw F (StableArity.double_option_iff.mpr h) k (cutLabels e) (normalizeMain C h x) 1 := by
  suffices Restricts F h k e from this x
  clear x
  classical
  generalize hc : Fintype.card T = n
  induction n using Nat.strong_induction_on generalizing T M S with
  | h n ih =>
    have two : 2 ≤ Fintype.card T := by
      simp only [StableArity, Nat.mul_zero, zero_add, Fintype.card_option] at k
      omega
    by_cases small : n = 2
    · let r : Bool ≃ T := Fintype.equivOfCardEq (by rw [hc, small, Fintype.card_bool])
      exact restricts_reindex F (restricts_pair F P K hK H h) r k e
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

private def external (p : T → ℕ) : Option T → ℕ
  | none => 0
  | some t => p t

private def targetPowers (e : M ⊕ T ≃ S) (p : T → ℕ) : S → ℕ :=
  (Sum.elim 0 p) ∘ e.symm

private theorem external_factor (P : PsiClasses C) (h : StableArity g (Option M))
    (k : StableArity 0 (Option T)) (e : M ⊕ T ≃ S) (p : T → ℕ) (x : C.H g (Option M)) :
    P.monomial g S ((StableArity.equiv e).mp (h.separating k)) (targetPowers e p) *
        raw F h k e x 1 =
      raw F h k e x (P.monomial 0 _ k (external p)) := by
  let a : M ⊕ T → ℕ := Sum.elim 0 p
  have left : PsiClasses.separatingLeftPowers a = fun _ ↦ 0 := by funext v; cases v <;> rfl
  have right : PsiClasses.separatingRightPowers a = external p := by funext v; cases v <;> rfl
  have eq := F.projection_formula g 0 M T h k
    (P.monomial g (M ⊕ T) (h.separating k) a) (x ⊗ₜ[R] 1)
  have hs := P.separating_monomial g 0 M T h k a
  simp only [Nat.add_zero] at hs
  rw [hs, left, right, P.monomial_zero, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one] at eq
  unfold raw
  rw [eq, map_mul, P.rename_monomial]
  rfl

omit [Fintype M] [Fintype T] [Fintype S] in
private theorem cut_powers (e : M ⊕ T ≃ S) (p : T → ℕ) :
    PsiClasses.nonseparatingPowers (targetPowers e p) = targetPowers (cutLabels e) p := by
  funext s
  obtain ⟨v, rfl⟩ := (cutLabels e).surjective s
  simp only [targetPowers, Function.comp_apply, Equiv.symm_apply_apply]
  rcases v with (_ | (_ | m)) | t
  · rfl
  · rfl
  · change Sum.elim (0 : M → ℕ) p (e.symm (e (.inl m))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · change Sum.elim (0 : M → ℕ) p (e.symm (e (.inr t))) = _
    rw [Equiv.symm_apply_apply]
    rfl

private theorem restrict_external (B : GluingForgetfulCompatibility F N)
    (P : PsiClasses C) (K : PsiForgetFormula P) (hK : TailCompatible K F N)
    (H : TailForgetCompatible C) (h : StableArity (g + 1) (Option M))
    (k : StableArity 0 (Option T)) (e : M ⊕ T ≃ S) (x : C.H (g + 1) (Option M)) (p : T → ℕ) :
    C.nonseparating g S ((StableArity.equiv e).mp (h.separating k))
        (raw F h k e x (P.monomial 0 _ k (external p))) =
      raw F (StableArity.double_option_iff.mpr h) k (cutLabels e) (normalizeMain C h x)
        (P.monomial 0 _ k (external p)) := by
  rw [← external_factor F P h k e, map_mul, P.nonseparating_monomial,
    nonseparating_main F B P K hK H, cut_powers, external_factor]

/-- Multiplication by the negative normal class solves for a cotangent
insertion on the tail's attaching flag, retaining the arbitrary opposite insertion. -/
private theorem tail_node (B : GluingForgetfulCompatibility F N)
    (P : PsiClasses C) (K : PsiForgetFormula P) (hK : TailCompatible K F N)
    (H : TailForgetCompatible C) (h : StableArity g (Option M))
    (k : StableArity 0 (Option T)) (e : M ⊕ T ≃ S) (x : C.H g (Option M)) (y : C.H 0 (Option T)) :
    raw F h k e x (P.psi 0 _ k none * y) =
      -(divisor F h k e * raw F h k e x y) - raw F h k e (P.psi g _ h none * x) y := by
  have eq := GiventalRationalTailNormal.mul_decorated_push F P B K hK H h k (x ⊗ₜ[R] y)
  simp only [neg_mul, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_neg, map_add] at eq
  have hh := congrArg
    (C.rename g _ _ (h.separating k) ((StableArity.equiv e).mp (h.separating k)) e) eq
  simp only [map_mul, map_neg, map_add] at hh
  unfold divisor raw
  linear_combination hh

private theorem normalize_node (P : PsiClasses C) (h : StableArity (g + 1) (Option M)) :
    normalizeMain C h (P.psi (g + 1) _ h none) =
      P.psi g _ (StableArity.double_option_iff.mpr h) none := by
  simp only [normalizeMain, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, P.nonseparating_psi,
    P.rename_psi]
  rfl

/-- The transverse pullback transports an arbitrary main-vertex insertion and
every cotangent power on the rational component, including its node flag. -/
theorem nonseparating_monomial (B : GluingForgetfulCompatibility F N)
    (P : PsiClasses C) (K : PsiForgetFormula P) (hK : TailCompatible K F N)
    (H : TailForgetCompatible C) (h : StableArity (g + 1) (Option M))
    (k : StableArity 0 (Option T)) (e : M ⊕ T ≃ S) (x : C.H (g + 1) (Option M))
    (powers : Option T → ℕ) :
    C.nonseparating g S ((StableArity.equiv e).mp (h.separating k))
        (raw F h k e x (P.monomial 0 _ k powers)) =
      raw F (StableArity.double_option_iff.mpr h) k (cutLabels e)
        (normalizeMain C h x) (P.monomial 0 _ k powers) := by
  let p : T → ℕ := fun t ↦ powers (some t)
  let y := P.monomial 0 _ k (external p)
  let hm := StableArity.double_option_iff.mpr h
  have split : P.monomial 0 _ k powers = P.psi 0 _ k none ^ powers none * y := by
    simp only [PsiClasses.monomial, y, p, Fintype.prod_option, external, pow_zero, one_mul]
  rw [split]
  generalize powers none = n
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, one_mul]
    exact restrict_external F B P K hK H h k e x p
  | succ n ih =>
    rw [pow_succ', mul_assoc, tail_node F B P K hK H h k e,
      tail_node F B P K hK H hm k (cutLabels e), map_sub, map_neg, map_mul,
      nonseparating_divisor F B P K hK, ih, ih, map_mul, normalize_node]

/-- The old attaching flag keeps its original power; both new handle flags have
power zero, followed by the old exterior powers. -/
def cutMainPowers (p : Option M → ℕ) : Option (Option (Option M)) → ℕ :=
  PsiClasses.nonseparatingPowers p ∘ (forgetNonseparatingEquiv M).symm

/-- The realized decorated stratum restricts to the cut tail with both attaching powers. -/
theorem bridge_stratum
    (B : GluingForgetfulCompatibility F N) (P : PsiClasses C)
    (K : PsiForgetFormula P) (hK : TailCompatible K F N) (H : TailForgetCompatible C)
    (Z : ∀ l V, [Fintype V] → StrataRealization C l V)
    (h : StableArity (g + 1) (Option M)) (k : StableArity 0 (Option T)) (e : M ⊕ T ≃ S)
    (p : Option M → ℕ) (q : Option T → ℕ)
    (ht : ((GiventalNodeFactorization.bridge h k).relabel e).Compatible Z F N)
    (pt : ((GiventalNodeFactorization.bridge h k).relabel e).CotangentCompatible Z P)
    (hs : ((GiventalNodeFactorization.bridge (StableArity.double_option_iff.mpr h) k).relabel
      (cutLabels e)).Compatible Z F N)
    (ps : ((GiventalNodeFactorization.bridge (StableArity.double_option_iff.mpr h) k).relabel
      (cutLabels e)).CotangentCompatible Z P) :
    let top := ((GiventalNodeFactorization.bridge h k).relabel e).decoratedStratum (p, q)
    let cut := ((GiventalNodeFactorization.bridge (StableArity.double_option_iff.mpr h) k).relabel
      (cutLabels e)).decoratedStratum (cutMainPowers p, q)
    C.nonseparating g S ((StableArity.equiv e).mp (h.separating k))
      ((Z (g + 1) S).map (StrataModule.basis top)) =
      (Z g (Option (Option S))).map (StrataModule.basis cut) := by
  dsimp only
  rw [GluingExpression.map_decoratedStratum_eq_classValue Z F N P _ _ ht pt]
  let hm := StableArity.double_option_iff.mpr h
  let cut := (GiventalNodeFactorization.bridge hm k).relabel (cutLabels e)
  let d : cut.CotangentDecoration := (cutMainPowers p, q)
  have replay := GluingExpression.map_decoratedStratum_eq_classValue Z F N P cut d hs ps
  refine Eq.trans ?_ replay.symm
  change C.nonseparating g S _ (raw F h k e (P.monomial (g + 1) _ h p) (P.monomial 0 _ k q)) =
    raw F hm k (cutLabels e) (P.monomial g _ hm (cutMainPowers p)) (P.monomial 0 _ k q)
  rw [nonseparating_monomial F B P K hK H]
  congr 1
  simp only [normalizeMain, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    P.nonseparating_monomial, P.rename_monomial, cutMainPowers, Function.comp_def]

/-- Restriction of an individual realized, automorphism-weighted graph term
with independent component and half-edge cotangent powers. The normalized
graph carries the original packet coefficient and the transverse multiplicity one. -/
theorem bridge_term {A ι W : Type*} [CommRing A] [Algebra ℚ A] [Fintype ι] {n : ℕ}
    (J : GiventalGraphAction.Factors n A ι W) (out : A → R) (a : S → W)
    (B : GluingForgetfulCompatibility F N) (P : PsiClasses C)
    (K : PsiForgetFormula P) (hK : TailCompatible K F N) (H : TailForgetCompatible C)
    (Z : ∀ l V, [Fintype V] → StrataRealization C l V)
    (h : StableArity (g + 1) (Option M)) (k : StableArity 0 (Option T)) (e : M ⊕ T ≃ S)
    (p : Option M → ℕ) (q : Option T → ℕ)
    (ht : ((GiventalNodeFactorization.bridge h k).relabel e).Compatible Z F N)
    (pt : ((GiventalNodeFactorization.bridge h k).relabel e).CotangentCompatible Z P)
    (hs : ((GiventalNodeFactorization.bridge (StableArity.double_option_iff.mpr h) k).relabel
      (cutLabels e)).Compatible Z F N)
    (ps : ((GiventalNodeFactorization.bridge (StableArity.double_option_iff.mpr h) k).relabel
      (cutLabels e)).CotangentCompatible Z P) :
    let top := ((GiventalNodeFactorization.bridge h k).relabel e).decoratedStratum (p, q)
    let cut := ((GiventalNodeFactorization.bridge (StableArity.double_option_iff.mpr h) k).relabel
      (cutLabels e)).decoratedStratum (cutMainPowers p, q)
    let w := out (J.stratumCoefficient top a)
    C.nonseparating g S ((StableArity.equiv e).mp (h.separating k))
      (w • (Z (g + 1) S).map (StrataModule.basis top)) =
      w • (Z g (Option (Option S))).map (StrataModule.basis cut) := by
  dsimp only
  rw [map_smul, bridge_stratum F B P K hK H Z h k e p q ht pt hs ps]

end AxiomaticGW.GKM.GiventalDecoratedRationalTail
