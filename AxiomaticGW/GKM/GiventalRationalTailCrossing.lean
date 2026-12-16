/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalSeparatingRationalTail
public import AxiomaticGW.GKM.GiventalDimensionOneSewing

/-! # Incompatible separating boundaries and rational-tail divisors

The tail has marked points on both sides of the cutting node. On each side
either the genus is positive or a marking outside the tail survives. These
conditions exclude refinements in which an entire rational side of the cut
lies inside the tail. With them, the separating pullback vanishes.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalRationalTailCrossing
open GiventalRationalTailRestriction PsiBoundaryExpansion
open scoped TensorProduct

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C} (F : SeparatingPushforward C I)
    {N : NonseparatingPushforward C I}
    {g h : ℕ} {A B X Y S U : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    [Fintype S] [Fintype U]

/-- Label the target after assigning each tail and non-tail marking to its side of the cut. -/
def labels (e : A ⊕ X ≃ S) (f : B ⊕ Y ≃ U) : (A ⊕ B) ⊕ (X ⊕ Y) ≃ S ⊕ U :=
  (Equiv.sumSumSumComm A B X Y).trans (e.sumCongr f)

omit [Fintype X] in
/-- Replacing the one retained anchor by all tail markings on this side preserves stability. -/
theorem component [Nonempty X] (l : StableArity g (Option (Option A))) (e : A ⊕ X ≃ S) :
    StableArity g (Option S) := by
  letI : Finite X := Finite.of_injective (fun x : X ↦ e (.inr x))
    (fun _ _ he ↦ Sum.inr.inj (e.injective he))
  letI := Fintype.ofFinite X
  have c := Fintype.card_congr e
  rw [Fintype.card_sum] at c
  have p := Fintype.card_pos (α := X)
  simp only [StableArity, Fintype.card_option] at l ⊢
  omega

/-- The complement of the full tail remains stable after gluing the two sides. -/
theorem mainStable (l : StableArity g (Option (Option A)))
    (r : StableArity h (Option (Option B))) : StableArity (g + h) (Option (A ⊕ B)) := by
  simp only [StableArity, Fintype.card_option, Fintype.card_sum] at l r ⊢
  omega

/-- A tail with an old mark on each side has at least three special points. -/
theorem tailArity (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] :
    StableArity 0 (Option (X ⊕ Y)) := by
  have hx := Fintype.card_pos (α := X)
  have hy := Fintype.card_pos (α := Y)
  simp only [StableArity, Nat.mul_zero, zero_add, Fintype.card_option, Fintype.card_sum]
  omega

private def Vanishes [Nonempty X] [Nonempty Y] (l : StableArity g (Option (Option A)))
    (r : StableArity h (Option (Option B))) (e : A ⊕ X ≃ S) (f : B ⊕ Y ≃ U) : Prop :=
  C.separating g h S U (component l e) (component r f)
    (divisor F (mainStable l r) (tailArity X Y) (labels e f)) = 0

private theorem cast_divisor {p q : ℕ} (eq : p = q) {M T V : Type} [Fintype M] [Fintype T]
    [Fintype V] (m : StableArity p (Option M)) (k : StableArity 0 (Option T)) (e : M ⊕ T ≃ V) :
    EvenGradedAlgebra.congr (congrArg (fun y ↦ C.H y V) eq) (divisor F m k e) =
      divisor F (eq ▸ m) k e := by
  subst q
  rfl

private theorem swap [Nonempty X] [Nonempty Y] {l : StableArity g (Option (Option A))}
    {r : StableArity h (Option (Option B))} {e : A ⊕ X ≃ S} {f : B ⊕ Y ≃ U}
    (v : Vanishes F l r e f) : Vanishes F r l f e := by
  have hs := DFunLike.congr_fun (C.separating_swap g h S U (component l e) (component r f))
    (divisor F (mainStable l r) (tailArity X Y) (labels e f))
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hs
  rw [v, map_zero, cast_divisor F (Nat.add_comm g h) (mainStable l r) (tailArity X Y)
    (labels e f), rename_divisor F] at hs
  unfold Vanishes
  rw [← divisor_reindex F (mainStable r l) (tailArity X Y) (tailArity Y X)
    (Equiv.sumComm X Y) (labels f e)]
  apply Eq.trans _ hs.symm
  apply congrArg (C.separating h g U S (component r f) (component l e))
  apply divisor_eq
  rintro (x | y) <;> rfl

private theorem transport [Nonempty X] [Nonempty Y] {X' Y' S' U' : Type}
    [Fintype X'] [Fintype Y'] [Fintype S'] [Fintype U'] [Nonempty X'] [Nonempty Y']
    {l : StableArity g (Option (Option A))} {r : StableArity h (Option (Option B))}
    {e : A ⊕ X ≃ S} {f : B ⊕ Y ≃ U} (v : Vanishes F l r e f)
    (x : X ≃ X') (y : Y ≃ Y') (e' : A ⊕ X' ≃ S') (f' : B ⊕ Y' ≃ U') :
    Vanishes F l r e' f' := by
  let p := e.symm.trans (((Equiv.refl A).sumCongr x).trans e')
  let q := f.symm.trans (((Equiv.refl B).sumCongr y).trans f')
  have hn := DFunLike.congr_fun (C.separating_natural g h S U S' U' (component l e)
    (component r f) (component l e') (component r f') p q)
    (divisor F (mainStable l r) (tailArity X Y) (labels e f))
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hn
  rw [v, map_zero, rename_divisor F] at hn
  unfold Vanishes
  rw [← divisor_reindex F (mainStable l r) (tailArity X Y) (tailArity X' Y') (x.sumCongr y)
    (labels e' f')]
  apply Eq.trans _ hn.symm
  apply congrArg (C.separating g h S' U' (component l e') (component r f'))
  apply divisor_eq
  rintro (a | b)
  · change Sum.inl (e' (.inr (x a))) = Sum.inl (p (e (.inr a)))
    simp only [p, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]
  · change Sum.inr (f' (.inr (y b))) = Sum.inr (q (f (.inr b)))
    simp only [q, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]

private def anchor (A : Type) : A ⊕ PUnit ≃ Option A := (Equiv.optionEquivSumPUnit A).symm

private def pair : Bool ≃ PUnit ⊕ PUnit where
  toFun b := if b then .inl PUnit.unit else .inr PUnit.unit
  invFun := Sum.elim (fun _ ↦ true) (fun _ ↦ false)
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (⟨⟩ | ⟨⟩) <;> rfl

private theorem pair_left (P : PsiClasses C) (Kψ : PsiForgetFormula P)
    (hK : TailCompatible Kψ F N) (H : TailForgetCompatible C)
    (l : StableArity g (Option (Option A))) (r : StableArity h (Option (Option B)))
    (ls : StableArity g (Option A)) : Vanishes F l r (anchor A) (anchor B) := by
  classical
  let E := optionSumEquivLeft A (Option B)
  let t := (Sum.inr (none : Option B) : A ⊕ Option B)
  let σ := C.rename g _ _ ls.option ls.option (swapDoubleOption A)
  let rid : C.H h (Option (Option B)) ≃ₐ[K] C.H h (Option (Option B)) := AlgEquiv.refl
  have old := GiventalTailSewing.separating_opposite_side F N P Kψ hK H ls r (none : Option B) 1
  change Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id K _) (C.separating g h (Option A)
    (Option B) l r (C.rename (g + h) _ _ _ _ E (tailPush F (ls.separating r) t 1))) = 0 at old
  rw [tailPush_divisor, rename_divisor] at old
  unfold Vanishes
  apply (Algebra.TensorProduct.congr σ rid).injective
  rw [map_zero]
  simp only [Algebra.TensorProduct.congr_apply, rid, AlgEquiv.refl_toAlgHom]
  rw [← divisor_reindex F (mainStable l r) tailStable (tailArity PUnit PUnit) pair]
  apply Eq.trans _ old
  apply congrArg (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id K (C.H h (Option (Option B)))))
  apply congrArg (C.separating g h (Option A) (Option B) l r)
  apply divisor_eq
  rintro (_ | _) <;> rfl

private theorem pair_small (l : StableArity g (Option (Option A)))
    (r : StableArity h (Option (Option B))) (hl : ¬StableArity g (Option A))
    (hr : ¬StableArity h (Option B)) : Vanishes F l r (anchor A) (anchor B) := by
  have dimA : StableArity.dimension g (Option (Option A)) = 0 := by
    simp only [StableArity, Fintype.card_option] at hl l
    simp only [StableArity.dimension, Fintype.card_option]
    omega
  have dimB : StableArity.dimension h (Option (Option B)) = 0 := by
    simp only [StableArity, Fintype.card_option] at hr r
    simp only [StableArity.dimension, Fintype.card_option]
    omega
  unfold Vanishes
  apply GiventalDimensionOneSewing.tensor_zero_above_dimensions l r (d := 1)
    (by rw [dimA, dimB]; decide)
  apply C.separating_degree
  unfold divisor
  apply C.rename_degree
  exact F.push_degree (g + h) 0 _ _ (mainStable l r) (tailArity PUnit PUnit) 0 _
    (tmul_mem_tensorDegree _ _ (i := 0) (j := 0)
      SetLike.GradedOne.one_mem SetLike.GradedOne.one_mem)

private theorem base (P : PsiClasses C) (Kψ : PsiForgetFormula P)
    (hK : TailCompatible Kψ F N) (H : TailForgetCompatible C)
    (l : StableArity g (Option (Option A))) (r : StableArity h (Option (Option B))) :
    Vanishes F l r (anchor A) (anchor B) := by
  classical
  by_cases hl : StableArity g (Option A)
  · exact pair_left F P Kψ hK H l r hl
  by_cases hr : StableArity h (Option B)
  · exact swap F (pair_left F P Kψ hK H r l hr)
  exact pair_small F l r hl hr

private theorem marked {M T : Type} [Fintype M] [Fintype T]
    (l : StableArity g (Option S)) (r : StableArity h (Option U))
    (m : StableArity (g + h) (Option M)) (k : StableArity 0 (Option T))
    (e : M ⊕ T ≃ Option (S ⊕ U)) :
    GiventalTailSewing.leftRestriction l r C (divisor F m k e) =
      Algebra.TensorProduct.map (C.rename g _ _ l.option l.option (swapDoubleOption S)).toAlgHom
        (AlgHom.id K _) (C.separating g h (Option S) U l.option r
          (divisor F m k (e.trans (optionSumEquivLeft S U)))) := by
  change Algebra.TensorProduct.map _ _ (C.separating _ _ _ _ _ _ (C.rename _ _ _ _ _ _ _)) = _
  rw [rename_divisor]

private theorem more [Nonempty X] [Nonempty Y] (G : GluingForgetfulCompatibility F N)
    (l : StableArity g (Option (Option A))) (r : StableArity h (Option (Option B)))
    (e : A ⊕ X ≃ S) (f : B ⊕ Y ≃ U) (v : Vanishes F l r e f)
    (vl : Vanishes F l.option r (leftLabels e) f) : Vanishes F l r (rightLabels e) f := by
  let st := component l e
  let su := component r f
  let M := mainStable l r
  let k := tailArity X Y
  let E := optionSumEquivLeft S U
  let σ := C.rename g _ _ st.option st.option (swapDoubleOption S)
  have he := congrArg (GiventalTailSewing.leftRestriction st su C)
    (forget_divisor F G M k (labels e f) (st.separating su))
  have hf (z : C.H (g + h) (S ⊕ U)) : GiventalTailSewing.leftRestriction st su C
      (C.forget (g + h) _ (st.separating su) z) = Algebra.TensorProduct.map
        (C.forget g _ st) (AlgHom.id K _) (C.separating g h S U st su z) :=
    (DFunLike.congr_fun (C.forget_separating_left g h S U st su) z).symm
  rw [hf, v, map_zero, map_add, marked, marked] at he
  have dl : divisor F M.option k ((leftLabels (labels e f)).trans E) =
      divisor F (mainStable l.option r) k (labels (leftLabels e) f) := by
    apply divisor_eq
    rintro (x | y) <;> rfl
  have dr : divisor F M k.option ((rightLabels (labels e f)).trans E) =
      divisor F M (tailArity (Option X) Y) (labels (rightLabels e) f) := by
    rw [← divisor_reindex F M k.option (tailArity (Option X) Y) (optionSumEquivLeft X Y)]
    apply divisor_eq
    rintro (_ | (x | y)) <;> rfl
  rw [dl, vl, map_zero, zero_add, dr] at he
  unfold Vanishes
  let rid : C.H h (Option U) ≃ₐ[K] C.H h (Option U) := AlgEquiv.refl
  apply (Algebra.TensorProduct.congr σ rid).injective
  rw [map_zero]
  exact he.symm

/-- The stability of the component retaining the anchor and the cutting flag
amounts precisely to positive genus or an old mark outside the tail. -/
theorem complement_stable_iff (g : ℕ) (A : Type) [Fintype A] :
    StableArity g (Option (Option A)) ↔ 0 < g ∨ Nonempty A := by
  rw [← Fintype.card_pos_iff]
  simp only [StableArity, Fintype.card_option]
  omega

/-- On an ordered boundary, a rational tail that crosses the cut and whose
complement survives on both sides has zero pullback. Positive genus can
replace an outside marking on either side. Two rational three-point factors
are included by their common dimension-zero bound. -/
theorem vanishing [Nonempty X] [Nonempty Y] (G : GluingForgetfulCompatibility F N)
    (P : PsiClasses C) (Kψ : PsiForgetFormula P) (hK : TailCompatible Kψ F N)
    (H : TailForgetCompatible C) (l : StableArity g (Option (Option A)))
    (r : StableArity h (Option (Option B))) (e : A ⊕ X ≃ S) (f : B ⊕ Y ≃ U) :
    C.separating g h S U (component l e) (component r f)
      (divisor F (mainStable l r) (tailArity X Y) (labels e f)) = 0 := by
  classical
  change Vanishes F l r e f
  generalize hc : Fintype.card X + Fintype.card Y = n
  induction n using Nat.strong_induction_on generalizing g h A B X Y S U with
  | h n ih =>
    have hX := Fintype.card_pos (α := X)
    have hY := Fintype.card_pos (α := Y)
    by_cases hx : 1 < Fintype.card X
    · obtain ⟨x⟩ := Fintype.card_pos_iff.mp hX
      let X' := {i : X // i ≠ x}
      let a : Option X' ≃ X := Equiv.optionSubtypeNe x
      have card : Fintype.card X' + 1 = Fintype.card X := by
        simpa only [Fintype.card_option] using Fintype.card_congr a
      letI : Nonempty X' := Fintype.card_pos_iff.mp (by omega)
      let p := Equiv.refl (A ⊕ X')
      have old : Vanishes F l r p f := ih _ (by omega) l r p f rfl
      have vl : Vanishes F l.option r (leftLabels p) f := ih _ (by omega) l.option r _ f rfl
      exact transport F (more F G l r p f old vl) a (Equiv.refl Y) e f
    · by_cases hy : 1 < Fintype.card Y
      · obtain ⟨y⟩ := Fintype.card_pos_iff.mp hY
        let Y' := {i : Y // i ≠ y}
        let a : Option Y' ≃ Y := Equiv.optionSubtypeNe y
        have card : Fintype.card Y' + 1 = Fintype.card Y := by
          simpa only [Fintype.card_option] using Fintype.card_congr a
        letI : Nonempty Y' := Fintype.card_pos_iff.mp (by omega)
        let p := Equiv.refl (B ⊕ Y')
        have old : Vanishes F r l p e := ih _ (by omega) r l p e rfl
        have vl : Vanishes F r.option l (leftLabels p) e := ih _ (by omega) r.option l _ e rfl
        exact swap F (transport F (more F G r l p e old vl) a (Equiv.refl X) f e)
      · let x : PUnit ≃ X := Fintype.equivOfCardEq (by rw [Fintype.card_punit]; omega)
        let y : PUnit ≃ Y := Fintype.equivOfCardEq (by rw [Fintype.card_punit]; omega)
        exact transport F (base F P Kψ hK H l r) x y e f

section Raw
variable {M T : Type} [Fintype M] [Fintype T]

private abbrev Left {V L R : Type} (w : V → L ⊕ R) := {a : V // ∃ s, w a = .inl s}

private def leftLabel {V L R : Type} (w : V → L ⊕ R) (a : Left w) : L := a.2.choose

private theorem label_spec {V L R : Type} (w : V → L ⊕ R) (a : Left w) :
    w a.val = Sum.inl (leftLabel w a) := a.2.choose_spec

private def firstLabels {M T S U : Type} (q : M ⊕ T ≃ S ⊕ U) :
    Left (fun m ↦ q (.inl m)) ⊕ Left (fun t ↦ q (.inr t)) ≃ S := by
  let old := fun m : M ↦ q (.inl m)
  let leg := fun t : T ↦ q (.inr t)
  let v : Left old ⊕ Left leg → S := Sum.elim (leftLabel old) (leftLabel leg)
  have hv (x : Left old ⊕ Left leg) : q (Sum.map Subtype.val Subtype.val x) = .inl (v x) := by
    rcases x with a | b
    · exact label_spec old a
    · exact label_spec leg b
  apply Equiv.ofBijective v
  constructor
  · intro a b hab
    have hh := q.injective ((hv a).trans ((congrArg Sum.inl hab).trans (hv b).symm))
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj hh))
    · cases hh
    · cases hh
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj hh))
  · intro s
    obtain ⟨a, ha⟩ := q.surjective (.inl s)
    rcases a with m | t
    · let a : Left old := ⟨m, s, ha⟩
      exact ⟨.inl a, Sum.inl.inj ((hv (.inl a)).symm.trans ha)⟩
    · let a : Left leg := ⟨t, s, ha⟩
      exact ⟨.inr a, Sum.inl.inj ((hv (.inr a)).symm.trans ha)⟩

private theorem first_tail {M T S U : Type} (q : M ⊕ T ≃ S ⊕ U) (x : Left (fun t ↦ q (.inr t))) :
    q (.inr x.val) = Sum.inl (firstLabels q (.inr x)) := label_spec (fun t ↦ q (.inr t)) x

private def partition {T S U : Type} (w : T → S ⊕ U) :
    Left w ⊕ Left (fun t ↦ (w t).swap) ≃ T := by
  let v : Left w ⊕ Left (fun t ↦ (w t).swap) → T := Sum.elim Subtype.val Subtype.val
  have dis (x : Left w) (y : Left (fun t ↦ (w t).swap)) : x.val ≠ y.val := by
    intro hh
    obtain ⟨s, hs⟩ := x.property
    obtain ⟨u, hu⟩ := y.property
    change (w y.val).swap = .inl u at hu
    rw [← hh, hs, Sum.swap_inl] at hu
    cases hu
  refine Equiv.ofBijective v ⟨?_, ?_⟩
  · rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (dis x y h).elim
    · exact (dis y x h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  · intro t
    rcases he : w t with s | u
    · exact ⟨.inl ⟨t, s, he⟩, rfl⟩
    · exact ⟨.inr ⟨t, u, by change (w t).swap = _; rw [he, Sum.swap_inr]⟩, rfl⟩

/-- Test a submitted raw divisor directly by its old marking labels. The first two
witnesses place tail marks on different sides. On a rational cutting component
an outside marking is required to distinguish a crossing from a nested boundary. -/
theorem vanishing_of_labels (G : GluingForgetfulCompatibility F N)
    (P : PsiClasses C) (Kψ : PsiForgetFormula P) (hK : TailCompatible Kψ F N)
    (H : TailForgetCompatible C) (l : StableArity g (Option S)) (r : StableArity h (Option U))
    (m : StableArity (g + h) (Option M)) (k : StableArity 0 (Option T)) (q : M ⊕ T ≃ S ⊕ U)
    (xl : ∃ t s, q (.inr t) = .inl s) (xr : ∃ t u, q (.inr t) = .inr u)
    (ml : 0 < g ∨ ∃ a s, q (.inl a) = .inl s) (mr : 0 < h ∨ ∃ a u, q (.inl a) = .inr u) :
    C.separating g h S U l r (divisor F m k q) = 0 := by
  classical
  let p := q.trans (Equiv.sumComm S U)
  let A := Left (fun a ↦ q (.inl a))
  let B := Left (fun a ↦ p (.inl a))
  let X := Left (fun t ↦ q (.inr t))
  let Y := Left (fun t ↦ p (.inr t))
  letI : Nonempty X := by obtain ⟨x,s,hs⟩ := xl; exact ⟨⟨x,s,hs⟩⟩
  letI : Nonempty Y := by
    obtain ⟨y,u,hu⟩ := xr
    exact ⟨⟨y,u,show (q (.inr y)).swap = .inl u by rw [hu, Sum.swap_inr]⟩⟩
  have hl : StableArity g (Option (Option A)) := (complement_stable_iff g A).mpr
    (ml.imp_right fun ⟨a,s,hs⟩ ↦ ⟨⟨a,s,hs⟩⟩)
  have hr : StableArity h (Option (Option B)) := (complement_stable_iff h B).mpr
    (mr.imp_right fun ⟨b,u,hu⟩ ↦ ⟨⟨b,u,show (q (.inl b)).swap = .inl u by rw [hu, Sum.swap_inr]⟩⟩)
  let e := firstLabels q
  let f := firstLabels p
  have v := vanishing F G P Kψ hK H hl hr e f
  have eq : divisor F m k q = divisor F (mainStable hl hr) (tailArity X Y) (labels e f) := by
    let b : X ⊕ Y ≃ T := partition (fun t ↦ q (.inr t))
    rw [← divisor_reindex F m (tailArity X Y) k b q]
    apply divisor_eq
    rintro (x | y)
    · exact first_tail q x
    · apply (Equiv.sumComm S U).injective
      exact first_tail p y
  rw [eq]
  exact v

/-- An incompatible rational-tail term in the imported graph vanishes with its
original graph coefficient, for any additive or coefficient-extracting output. -/
theorem bridge_term {A W ι : Type*} [CommRing A] [Algebra ℚ A] [Fintype ι] {n : ℕ}
    (J : GiventalGraphAction.Factors n A ι W) (out : A → K) (a : S ⊕ U → W)
    (G : GluingForgetfulCompatibility F N) (P : PsiClasses C) (Kψ : PsiForgetFormula P)
    (hK : TailCompatible Kψ F N) (H : TailForgetCompatible C)
    (Z : ∀ g S, [Fintype S] → StrataRealization C g S) (l : StableArity g (Option S))
    (r : StableArity h (Option U)) (m : StableArity (g + h) (Option M))
    (k : StableArity 0 (Option T)) (q : M ⊕ T ≃ S ⊕ U)
    (xl : ∃ t s, q (.inr t) = .inl s) (xr : ∃ t u, q (.inr t) = .inr u)
    (ml : 0 < g ∨ ∃ i s, q (.inl i) = .inl s) (mr : 0 < h ∨ ∃ i u, q (.inl i) = .inr u)
    (hz : ((GiventalNodeFactorization.bridge m k).relabel q).Compatible Z F N) :
    let t := ((GiventalNodeFactorization.bridge m k).relabel q).stratum
    C.separating g h S U l r (out (J.stratumCoefficient t a) •
      (Z (g + h) (S ⊕ U)).map (StrataModule.basis t)) = 0 := by
  dsimp only
  rw [map_smul]
  have hv := (congrArg (C.separating g h S U l r)
    (GluingExpression.map_stratum_eq_classValue Z F N _ hz)).trans
    (vanishing_of_labels F G P Kψ hK H l r m k q xl xr ml mr)
  rw [hv, smul_zero]

end Raw
end AxiomaticGW.GKM.GiventalRationalTailCrossing
