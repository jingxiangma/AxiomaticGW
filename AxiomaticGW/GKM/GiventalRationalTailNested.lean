/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRationalTailNormal

/-! # Nested separating rational tails

Cutting off a proper rational subtail retains its attaching flag as a marking
of the larger tail on the opposite factor. The first additional marking is
obtained by subtracting the two self-normal classes in forgetful base change.
Each subsequent marking follows from the two placements of a forgotten mark.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalRationalTailNested
open GiventalRationalTailRestriction PsiBoundaryExpansion
open scoped TensorProduct

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C} (F : SeparatingPushforward C I)
    {N : NonseparatingPushforward C I} {g : ℕ}
    {M X S U : Type} [Fintype M] [Fintype X] [Fintype S] [Fintype U]

/-- The ambient tail carries the old marks from the intermediate component and
all marks from the rational subtail. -/
def ambientLabels (e : M ⊕ X ≃ S) (U : Type) : M ⊕ (X ⊕ U) ≃ S ⊕ U :=
  (Equiv.sumAssoc M X U).symm.trans (e.sumCongr (Equiv.refl U))

/-- Contracting the intermediate edge preserves stability of the outer rational tail. -/
theorem outerStable (k : StableArity 0 (Option U)) (X : Type) [Fintype X] :
    StableArity 0 (Option (X ⊕ U)) := by
  simp only [StableArity, Nat.mul_zero, zero_add, Fintype.card_option, Fintype.card_sum] at k ⊢
  omega

/-- The rational intermediate component has two nodes and at least one old mark. -/
theorem middleStable (X : Type) [Fintype X] [Nonempty X] : StableArity 0 (Option (Option X)) := by
  have hx := Fintype.card_pos (α := X)
  simp only [StableArity, Nat.mul_zero, zero_add, Fintype.card_option]
  omega

omit [Fintype X] in
private theorem component [Nonempty X] (m : StableArity g (Option M)) (e : M ⊕ X ≃ S) :
    StableArity g (Option S) := by
  letI : Finite X := Finite.of_injective (fun x : X ↦ e (.inr x))
    (fun _ _ he ↦ Sum.inr.inj (e.injective he))
  letI := Fintype.ofFinite X
  exact (StableArity.equiv (rightLabels e)).mp (m.separating (middleStable X))

private def Nested [Nonempty X] (m : StableArity g (Option M)) (k : StableArity 0 (Option U))
    (e : M ⊕ X ≃ S) : Prop :=
  C.separating g 0 S U (component m e) k (divisor F m (outerStable k X) (ambientLabels e U)) =
    divisor F m (middleStable X) (rightLabels e) ⊗ₜ[K] (1 : C.H 0 (Option U))

private theorem marked_divisor {A Q : Type} [Fintype A] [Fintype Q]
    (s : StableArity g (Option S)) (k : StableArity 0 (Option U))
    (m : StableArity g (Option A)) (t : StableArity 0 (Option Q))
    (p : A ⊕ Q ≃ Option (S ⊕ U)) :
    GiventalTailSewing.leftRestriction s k C (divisor F m t p) =
      Algebra.TensorProduct.map (C.rename g _ _ s.option s.option (swapDoubleOption S)).toAlgHom
        (AlgHom.id K _) (C.separating g 0 (Option S) U s.option k
          (divisor F m t (p.trans (optionSumEquivLeft S U)))) := by
  change Algebra.TensorProduct.map _ _ (C.separating _ _ _ _ _ _ (C.rename _ _ _ _ _ _ _)) = _
  rw [rename_divisor]

private theorem left_forget (s : StableArity g (Option S)) (k : StableArity 0 (Option U))
    (z : C.H g (S ⊕ U)) :
    GiventalTailSewing.leftRestriction s k C (C.forget g _ (s.separating k) z) =
      Algebra.TensorProduct.map (C.forget g _ s) (AlgHom.id K _) (C.separating g 0 S U s k z) :=
  (DFunLike.congr_fun (C.forget_separating_left g 0 S U s k) z).symm

private def single (M : Type) : M ⊕ PUnit ≃ Option M := (Equiv.optionEquivSumPUnit M).symm

private def pair : Bool ≃ Option PUnit where
  toFun b := if b then some PUnit.unit else none
  invFun := Option.isSome
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | ⟨⟩) <;> rfl

private theorem start (B : GluingForgetfulCompatibility F N) (P : PsiClasses C)
    (Kψ : PsiForgetFormula P) (hK : TailCompatible Kψ F N) (H : TailForgetCompatible C)
    (m : StableArity g (Option M)) (k : StableArity 0 (Option U)) : Nested F m k (single M) := by
  classical
  let e := Equiv.refl (M ⊕ U)
  let E := optionSumEquivLeft M U
  let σ := C.rename g _ _ m.option m.option (swapDoubleOption M)
  let b := (Equiv.sumComm PUnit U).trans (single U)
  have he := congrArg (GiventalTailSewing.leftRestriction m k C)
    (forget_divisor F B m k e (m.separating k))
  have old : divisor F m k e = F.push g 0 M U m k (1 ⊗ₜ[K] 1) := by
    simp only [divisor, e, C.rename_refl]
    rfl
  have same : divisor F m.option k ((leftLabels e).trans E) =
      F.push g 0 (Option M) U m.option k (1 ⊗ₜ[K] 1) := by
    have hu : (leftLabels e).trans E = Equiv.refl _ := by
      ext (i | j)
      · cases i <;> rfl
      · rfl
    simp only [hu, divisor, C.rename_refl]
    rfl
  rw [left_forget, old, GiventalRationalTailNormal.self_pullback_right F P B Kψ hK H,
    map_neg, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    forget_psi_eq F N P Kψ hK, TensorProduct.sub_tmul,
    map_add, marked_divisor, marked_divisor, same,
    GiventalRationalTailNormal.self_pullback_right F P B Kψ hK H, map_neg, map_add,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul] at he
  simp only [AlgEquiv.toAlgHom_apply, AlgHom.id_apply, map_one, P.rename_psi] at he
  have top : divisor F m k.option ((rightLabels e).trans E) =
      divisor F m (outerStable k PUnit) (ambientLabels (single M) U) := by
    rw [← divisor_reindex F m (outerStable k PUnit) k.option b]
    apply divisor_eq
    rintro (⟨⟩ | u) <;> rfl
  rw [top] at he
  unfold Nested
  let rid : C.H 0 (Option U) ≃ₐ[K] C.H 0 (Option U) := AlgEquiv.refl
  apply (Algebra.TensorProduct.congr σ rid).injective
  simp only [Algebra.TensorProduct.congr_apply, rid, AlgEquiv.refl_toAlgHom,
    Algebra.TensorProduct.map_tmul, map_one, AlgEquiv.toAlgHom_apply]
  have tail : σ (divisor F m (middleStable PUnit) (rightLabels (single M))) =
      tailPush F m none 1 := by
    change C.rename _ _ _ _ _ _ _ = _
    rw [rename_divisor, tailPush_divisor,
      ← divisor_reindex F m tailStable (middleStable PUnit) pair]
    apply divisor_eq
    rintro (_ | _) <;> rfl
  rw [tail]
  rw [show swapDoubleOption M none = some none from rfl] at he
  linear_combination -he

private theorem more [Nonempty X] (B : GluingForgetfulCompatibility F N)
    (m : StableArity g (Option M)) (k : StableArity 0 (Option U)) (e : M ⊕ X ≃ S)
    (a : Nested F m k e) (b : Nested F m.option k (leftLabels e)) :
    Nested F m k (rightLabels e) := by
  let s := component m e
  let E := optionSumEquivLeft S U
  let σ := C.rename g _ _ s.option s.option (swapDoubleOption S)
  have he := congrArg (GiventalTailSewing.leftRestriction s k C)
    (forget_divisor F B m (outerStable k X) (ambientLabels e U) (s.separating k))
  rw [left_forget, a, Algebra.TensorProduct.map_tmul, map_one,
    forget_divisor F B m (middleStable X) (rightLabels e) s, TensorProduct.add_tmul,
    map_add, marked_divisor, marked_divisor] at he
  have same : divisor F m.option (outerStable k X) ((leftLabels (ambientLabels e U)).trans E) =
      divisor F m.option (outerStable k X) (ambientLabels (leftLabels e) U) := by
    apply divisor_eq
    rintro (x | u) <;> rfl
  rw [same, b, Algebra.TensorProduct.map_tmul, map_one, AlgEquiv.toAlgHom_apply, rename_divisor]
    at he
  have sameOnSource : divisor F m.option (middleStable X)
      ((rightLabels (leftLabels e)).trans (swapDoubleOption S)) =
      divisor F m.option (middleStable X) (leftLabels (rightLabels e)) := by
    apply divisor_eq
    rintro (_ | x) <;> rfl
  rw [sameOnSource] at he
  have hv := (add_left_cancel he).symm
  have target : divisor F m (outerStable k X).option ((rightLabels (ambientLabels e U)).trans E) =
      divisor F m (outerStable k (Option X)) (ambientLabels (rightLabels e) U) := by
    rw [← divisor_reindex F m (outerStable k X).option (outerStable k (Option X))
      (optionSumEquivLeft X U)]
    apply divisor_eq
    rintro (_ | (x | u)) <;> rfl
  rw [target] at hv
  unfold Nested
  let rid : C.H 0 (Option U) ≃ₐ[K] C.H 0 (Option U) := AlgEquiv.refl
  apply (Algebra.TensorProduct.congr σ rid).injective
  simp only [Algebra.TensorProduct.congr_apply, rid, AlgEquiv.refl_toAlgHom]
  rw [hv, Algebra.TensorProduct.map_tmul, map_one]
  apply congrArg (· ⊗ₜ[K] (1 : C.H 0 (Option U)))
  change _ = C.rename _ _ _ _ _ _ _
  rw [rename_divisor, ← divisor_reindex F m (middleStable X).option (middleStable (Option X))
    (swapDoubleOption X) ((rightLabels (rightLabels e)).trans (swapDoubleOption S))]
  apply divisor_eq
  rintro (_ | (_ | x)) <;> rfl

private theorem transport [Nonempty X] {Y V : Type} [Fintype Y] [Nonempty Y] [Fintype V]
    (m : StableArity g (Option M)) (k : StableArity 0 (Option U)) (e : M ⊕ X ≃ S)
    (b : X ≃ Y) (f : M ⊕ Y ≃ V) (old : Nested F m k e) : Nested F m k f := by
  let a := e.symm.trans (((Equiv.refl M).sumCongr b).trans f)
  have hn := DFunLike.congr_fun (C.separating_natural g 0 S U V U (component m e) k
    (component m f) k a (Equiv.refl U)) (divisor F m (outerStable k X) (ambientLabels e U))
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hn
  rw [old, Algebra.TensorProduct.map_tmul, map_one, AlgEquiv.toAlgHom_apply, rename_divisor,
    rename_divisor] at hn
  have top : divisor F m (outerStable k X) ((ambientLabels e U).trans (a.sumCongr (Equiv.refl U))) =
      divisor F m (outerStable k Y) (ambientLabels f U) := by
    rw [← divisor_reindex F m (outerStable k X) (outerStable k Y) (b.sumCongr (Equiv.refl U))]
    apply divisor_eq
    rintro (x | u)
    · change Sum.inl (f (Sum.map id b (e.symm (e (.inr x))))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    · rfl
  rw [top] at hn
  refine hn.symm.trans (congrArg (· ⊗ₜ[K] (1 : C.H 0 (Option U))) ?_)
  rw [← divisor_reindex F m (middleStable X) (middleStable Y) b.optionCongr]
  apply divisor_eq
  rintro (_ | x)
  · rfl
  · change some (f (Sum.map id b (e.symm (e (.inr x))))) = _
    rw [Equiv.symm_apply_apply]
    rfl

/-- A proper rational subtail on the right restricts the enclosing divisor
to the opposite factor with coefficient one. The residual tail's marking
set is `Option X`, with its extra marking exactly the attaching flag. -/
theorem subtail_right [Nonempty X] (B : GluingForgetfulCompatibility F N)
    (P : PsiClasses C) (Kψ : PsiForgetFormula P) (hK : TailCompatible Kψ F N)
    (H : TailForgetCompatible C) (m : StableArity g (Option M)) (k : StableArity 0 (Option U))
    (e : M ⊕ X ≃ S) :
    C.separating g 0 S U ((StableArity.equiv (rightLabels e)).mp (m.separating (middleStable X))) k
      (divisor F m (outerStable k X) (ambientLabels e U)) =
      divisor F m (middleStable X) (rightLabels e) ⊗ₜ[K] (1 : C.H 0 (Option U)) := by
  classical
  change Nested F m k e
  generalize hc : Fintype.card X = n
  induction n using Nat.strong_induction_on generalizing M X S with
  | h n ih =>
    have pos := Fintype.card_pos (α := X)
    by_cases one : n = 1
    · let b : PUnit ≃ X := Fintype.equivOfCardEq (by rw [hc, one, Fintype.card_punit])
      exact transport F m k (single M) b e (start F B P Kψ hK H m k)
    · obtain ⟨x⟩ := ‹Nonempty X›
      let T := {t : X // t ≠ x}
      let b : Option T ≃ X := Equiv.optionSubtypeNe x
      have card : Fintype.card T + 1 = n := by
        simpa only [Fintype.card_option, hc] using Fintype.card_congr b
      haveI : Nonempty T := Fintype.card_pos_iff.mp (by omega)
      let base := Equiv.refl (M ⊕ T)
      have a : Nested F m k base := ih _ (by omega) m base rfl
      have a' : Nested F m.option k (leftLabels base) := ih _ (by omega) m.option _ rfl
      exact transport F m k (rightLabels base) b e (more F B m k base a a')

private theorem cast_divisor {h : ℕ} (q : g = h) (m : StableArity g (Option M))
    (k : StableArity 0 (Option X)) (e : M ⊕ X ≃ S) :
    EvenGradedAlgebra.congr (congrArg (fun j ↦ C.H j S) q) (divisor F m k e) =
      divisor F (q ▸ m) k e := by
  subst h
  rfl

/-- With the nested rational side first, the enclosing tail restricts on the
second tensor factor. -/
theorem subtail_left [Nonempty X] (B : GluingForgetfulCompatibility F N)
    (P : PsiClasses C) (Kψ : PsiForgetFormula P) (hK : TailCompatible Kψ F N)
    (H : TailForgetCompatible C) (m : StableArity g (Option M)) (k : StableArity 0 (Option U))
    (e : M ⊕ X ≃ S) :
    C.separating 0 g U S k ((StableArity.equiv (rightLabels e)).mp (m.separating (middleStable X)))
      (divisor F ((Nat.zero_add g).symm ▸ m) (outerStable k X)
       ((ambientLabels e U).trans (Equiv.sumComm S U))) =
      (1 : C.H 0 (Option U)) ⊗ₜ[K] divisor F m (middleStable X) (rightLabels e) := by
  have eq := DFunLike.congr_fun (C.separating_swap g 0 S U (component m e) k)
    (divisor F m (outerStable k X) (ambientLabels e U))
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at eq
  rw [subtail_right F B P Kψ hK H m k e, Algebra.TensorProduct.comm_tmul,
    cast_divisor F (Nat.add_comm g 0) m (outerStable k X) (ambientLabels e U), rename_divisor] at eq
  exact eq.symm

/-- The submitted graph coefficient multiplies the single residual divisor on
the normalization, including any automorphism factor already in that coefficient. -/
theorem bridge_term [Nonempty X] {A W ι : Type*} [CommRing A] [Algebra ℚ A] [Fintype ι] {n : ℕ}
    (J : GiventalGraphAction.Factors n A ι W) (out : A → K) (a : S ⊕ U → W)
    (B : GluingForgetfulCompatibility F N) (P : PsiClasses C) (Kψ : PsiForgetFormula P)
    (hK : TailCompatible Kψ F N) (H : TailForgetCompatible C)
    (Z : ∀ p A, [Fintype A] → StrataRealization C p A) (m : StableArity g (Option M))
    (k : StableArity 0 (Option U)) (e : M ⊕ X ≃ S)
    (ht : ((GiventalNodeFactorization.bridge m (outerStable k X)).relabel
      (ambientLabels e U)).Compatible Z F N)
    (hs : ((GiventalNodeFactorization.bridge m (middleStable X)).relabel
      (rightLabels e)).Compatible Z F N) :
    let top := ((GiventalNodeFactorization.bridge m (outerStable k X)).relabel
      (ambientLabels e U)).stratum
    let source := ((GiventalNodeFactorization.bridge m (middleStable X)).relabel
      (rightLabels e)).stratum
    let w := out (J.stratumCoefficient top a)
    C.separating g 0 S U ((StableArity.equiv (rightLabels e)).mp (m.separating (middleStable X))) k
      (w • (Z g (S ⊕ U)).map (StrataModule.basis top)) =
      w • ((Z g (Option S)).map (StrataModule.basis source) ⊗ₜ[K] (1 : C.H 0 (Option U))) := by
  dsimp only
  rw [map_smul]
  apply congrArg (_ • ·)
  exact (congrArg (C.separating g 0 S U (component m e) k)
    (GluingExpression.map_stratum_eq_classValue Z F N _ ht)).trans
    ((subtail_right F B P Kψ hK H m k e).trans (congrArg (· ⊗ₜ[K] (1 : C.H 0 (Option U)))
      (GluingExpression.map_stratum_eq_classValue Z F N _ hs).symm))

/-- The weighted graph term in the opposite submitted order. Its coefficient is
computed on the original labelled graph and the residual divisor is on the right. -/
theorem bridge_term_left [Nonempty X] {A W ι : Type*} [CommRing A] [Algebra ℚ A] [Fintype ι]
    {n : ℕ} (J : GiventalGraphAction.Factors n A ι W) (out : A → K) (a : U ⊕ S → W)
    (B : GluingForgetfulCompatibility F N) (P : PsiClasses C) (Kψ : PsiForgetFormula P)
    (hK : TailCompatible Kψ F N) (H : TailForgetCompatible C)
    (Z : ∀ p A, [Fintype A] → StrataRealization C p A) (m : StableArity g (Option M))
    (k : StableArity 0 (Option U)) (e : M ⊕ X ≃ S)
    (ht : ((GiventalNodeFactorization.bridge ((Nat.zero_add g).symm ▸ m) (outerStable k X)).relabel
      ((ambientLabels e U).trans (Equiv.sumComm S U))).Compatible Z F N)
    (hs : ((GiventalNodeFactorization.bridge m (middleStable X)).relabel
      (rightLabels e)).Compatible Z F N) :
    let main : StableArity (0 + g) (Option M) := (Nat.zero_add g).symm ▸ m
    let top := ((GiventalNodeFactorization.bridge main (outerStable k X)).relabel
      ((ambientLabels e U).trans (Equiv.sumComm S U))).stratum
    let source := ((GiventalNodeFactorization.bridge m (middleStable X)).relabel
      (rightLabels e)).stratum
    let w := out (J.stratumCoefficient top a)
    C.separating 0 g U S k ((StableArity.equiv (rightLabels e)).mp (m.separating (middleStable X)))
      (w • (Z (0 + g) (U ⊕ S)).map (StrataModule.basis top)) =
      w • ((1 : C.H 0 (Option U)) ⊗ₜ[K] (Z g (Option S)).map (StrataModule.basis source)) := by
  dsimp only
  rw [map_smul]
  apply congrArg (_ • ·)
  exact (congrArg (C.separating 0 g U S k (component m e))
    (GluingExpression.map_stratum_eq_classValue Z F N _ ht)).trans
    ((subtail_left F B P Kψ hK H m k e).trans (congrArg ((1 : C.H 0 (Option U)) ⊗ₜ[K] ·)
      (GluingExpression.map_stratum_eq_classValue Z F N _ hs).symm))

end AxiomaticGW.GKM.GiventalRationalTailNested
