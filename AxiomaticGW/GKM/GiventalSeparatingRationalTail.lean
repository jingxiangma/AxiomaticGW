/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRationalTailRestriction
public import AxiomaticGW.GKM.GiventalTailSewing

/-! # Transverse rational tails on a separating normalization

All marks of the rational tail lie on one side of the ordered node. The
complement on that side retains both cut flags and is stable. Pulling back
the actual divisor therefore gives the divisor of the same labelled tail on
that component, with coefficient one.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalSeparatingRationalTail
open GiventalRationalTailRestriction PsiBoundaryExpansion
open scoped TensorProduct

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C} (F : SeparatingPushforward C I)
    {N : NonseparatingPushforward C I} {g h : ℕ}
    {M T S U : Type} [Fintype M] [Fintype T] [Fintype S] [Fintype U]

/-- On contracting the outer node, move the opposite component's old labels
into the complement of the rational tail. -/
def ambientLabels (e : M ⊕ T ≃ S) (U : Type) : (M ⊕ U) ⊕ T ≃ S ⊕ U :=
  (Equiv.sumAssoc M U T).trans (((Equiv.refl M).sumCongr (Equiv.sumComm U T)).trans
    ((Equiv.sumAssoc M T U).symm.trans (e.sumCongr (Equiv.refl U))))

/-- The two distinct nodes survive on the first component of the common refinement. -/
theorem ambientStable (l : StableArity g (Option (Option M))) (r : StableArity h (Option U)) :
    StableArity (g + h) (Option (M ⊕ U)) :=
  (StableArity.equiv (optionSumEquivLeft M U).symm).mp (l.separating r)

private theorem sideStable (l : StableArity g (Option (Option M))) (k : StableArity 0 (Option T))
    (e : M ⊕ T ≃ S) : StableArity g (Option S) :=
  (StableArity.equiv (leftLabels e)).mp (l.separating k)

private def Restricts (l : StableArity g (Option (Option M))) (r : StableArity h (Option U))
    (k : StableArity 0 (Option T)) (e : M ⊕ T ≃ S) : Prop :=
  C.separating g h S U (sideStable l k e) r (divisor F (ambientStable l r) k (ambientLabels e U)) =
    divisor F l k (leftLabels e) ⊗ₜ[K] (1 : C.H h (Option U))

private theorem relabel {V : Type} [Fintype V]
    {l : StableArity g (Option (Option M))} {r : StableArity h (Option U)}
    {k : StableArity 0 (Option T)} {e : M ⊕ T ≃ S} (H : Restricts F l r k e) (e' : M ⊕ T ≃ V) :
    Restricts F l r k e' := by
  let a := e.symm.trans e'
  have hu := DFunLike.congr_fun (C.separating_natural g h S U V U (sideStable l k e) r
    (sideStable l k e') r a (Equiv.refl U)) (divisor F (ambientStable l r) k (ambientLabels e U))
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hu
  rw [H, Algebra.TensorProduct.map_tmul, map_one, AlgEquiv.toAlgHom_apply,
    rename_divisor, rename_divisor] at hu
  have hb : divisor F (ambientStable l r) k
      ((ambientLabels e U).trans (a.sumCongr (Equiv.refl U))) =
      divisor F (ambientStable l r) k (ambientLabels e' U) := by
    apply divisor_eq
    intro i
    change Sum.inl (e' (e.symm (e (.inr i)))) = Sum.inl (e' (.inr i))
    rw [Equiv.symm_apply_apply]
  rw [hb] at hu
  refine hu.symm.trans (congrArg (· ⊗ₜ[K] (1 : C.H h (Option U))) ?_)
  apply divisor_eq
  intro i
  change some (e' (e.symm (e (.inr i)))) = some (e' (.inr i))
  rw [Equiv.symm_apply_apply]

private theorem reindex {T' V : Type} [Fintype T'] [Fintype V]
    {l : StableArity g (Option (Option M))} {r : StableArity h (Option U)}
    {k : StableArity 0 (Option T)} {e : M ⊕ T ≃ S} (H : Restricts F l r k e)
    (u : T ≃ T') (k' : StableArity 0 (Option T')) (e' : M ⊕ T' ≃ V) :
    Restricts F l r k' e' := by
  let a := ((Equiv.refl M).sumCongr u).trans e'
  have he := relabel F H a
  unfold Restricts at he ⊢
  rw [← divisor_reindex F (ambientStable l r) k k' u (ambientLabels e' U),
    ← divisor_reindex F l k k' u (leftLabels e')]
  have ht : divisor F (ambientStable l r) k
      (((Equiv.refl (M ⊕ U)).sumCongr u).trans (ambientLabels e' U)) =
      divisor F (ambientStable l r) k (ambientLabels a U) := divisor_eq F _ _ _ _ _ fun _ ↦ rfl
  rw [ht, he]
  exact congrArg (· ⊗ₜ[K] (1 : C.H h (Option U))) (divisor_eq F _ _ _ _ _ fun _ ↦ rfl)

private theorem pair (P : PsiClasses C) (Kψ : PsiForgetFormula P)
    (hK : TailCompatible Kψ F N) (H : TailForgetCompatible C)
    (l : StableArity g (Option (Option M))) (r : StableArity h (Option U)) :
    Restricts F l r tailStable (pairLabels M) := by
  classical
  let s := (none : Option M)
  let A := Option M
  let E := (optionSumEquivLeft A U)
  let v := some s
  let u := (Sum.inl s : A ⊕ U)
  let σ := C.rename g _ _ l.option l.option (swapDoubleOption A)
  have old := GiventalTailSewing.separating_same_side F N P Kψ hK H l r s 1
  simp only [map_one, one_mul] at old
  change Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id K _) (C.separating g h (Option A) U _ r
    (C.rename (g + h) _ _ _ _ E (tailPush F (l.separating r) u 1))) =
    tailPush F l v 1 ⊗ₜ[K] _ at old
  rw [tailPush_divisor, rename_divisor, tailPush_divisor] at old
  have ht : divisor F (tailMainStable (l.separating r) u) tailStable ((tailLabels u).trans E) =
      divisor F (ambientStable l r) tailStable (ambientLabels (pairLabels M) U) := by
    apply divisor_eq
    rintro (_ | _) <;> rfl
  rw [ht] at old
  unfold Restricts
  let idU : C.H h (Option U) ≃ₐ[K] C.H h (Option U) := AlgEquiv.refl
  apply (Algebra.TensorProduct.congr σ idU).injective
  simp only [Algebra.TensorProduct.congr_apply, idU, AlgEquiv.refl_toAlgHom]
  rw [old, Algebra.TensorProduct.map_tmul, map_one]
  apply congrArg (· ⊗ₜ[K] (1 : C.H h (Option U)))
  change _ = C.rename g _ _ _ _ (swapDoubleOption A) _
  rw [rename_divisor]
  apply divisor_eq
  rintro (_ | _) <;> rfl

private theorem marked_divisor {A Q : Type} [Fintype A] [Fintype Q]
    (s : StableArity g (Option S)) (r : StableArity h (Option U))
    (m : StableArity (g + h) (Option A)) (k : StableArity 0 (Option Q))
    (p : A ⊕ Q ≃ Option (S ⊕ U)) :
    GiventalTailSewing.leftRestriction s r C (divisor F m k p) =
      Algebra.TensorProduct.map (C.rename g _ _ s.option s.option (swapDoubleOption S)).toAlgHom
        (AlgHom.id K _) (C.separating g h (Option S) U s.option r
          (divisor F m k (p.trans (optionSumEquivLeft S U)))) := by
  change Algebra.TensorProduct.map _ _ (C.separating _ _ _ _ _ _ (C.rename _ _ _ _ _ _ _)) = _
  rw [rename_divisor]

private theorem more (B : GluingForgetfulCompatibility F N)
    (l : StableArity g (Option (Option M))) (r : StableArity h (Option U))
    (k : StableArity 0 (Option T)) (e : M ⊕ T ≃ S)
    (H : Restricts F l r k e) (HL : Restricts F l.option r k (leftLabels e)) :
    Restricts F l r k.option (rightLabels e) := by
  let s := sideStable l k e
  let A := ambientStable l r
  let E := optionSumEquivLeft S U
  let σ := C.rename g _ _ s.option s.option (swapDoubleOption S)
  have he := congrArg (GiventalTailSewing.leftRestriction s r C)
    (forget_divisor F B A k (ambientLabels e U) (s.separating r))
  have hf (z : C.H (g + h) (S ⊕ U)) : GiventalTailSewing.leftRestriction s r C
      (C.forget (g + h) _ (s.separating r) z) = Algebra.TensorProduct.map (C.forget g _ s)
        (AlgHom.id K _) (C.separating g h S U s r z) :=
    (DFunLike.congr_fun (C.forget_separating_left g h S U s r) z).symm
  rw [hf, H, Algebra.TensorProduct.map_tmul, map_one, forget_divisor F B l k (leftLabels e) s,
    TensorProduct.add_tmul, map_add, marked_divisor, marked_divisor] at he
  have left : divisor F A.option k ((leftLabels (ambientLabels e U)).trans E) =
      divisor F (ambientStable l.option r) k (ambientLabels (leftLabels e) U) := by
    apply divisor_eq
    intro i
    rfl
  rw [left, HL, Algebra.TensorProduct.map_tmul, map_one, AlgEquiv.toAlgHom_apply, rename_divisor]
    at he
  have comp : divisor F l.option k ((leftLabels (leftLabels e)).trans (swapDoubleOption S)) =
      divisor F l.option k (leftLabels (leftLabels e)) := by
    apply divisor_eq
    intro i
    rfl
  rw [comp] at he
  have right := (add_left_cancel he).symm
  have tr : divisor F A k.option ((rightLabels (ambientLabels e U)).trans E) =
      divisor F (ambientStable l r) k.option (ambientLabels (rightLabels e) U) := by
    apply divisor_eq
    rintro (_ | i) <;> rfl
  rw [tr] at right
  unfold Restricts
  let idU : C.H h (Option U) ≃ₐ[K] C.H h (Option U) := AlgEquiv.refl
  apply (Algebra.TensorProduct.congr σ idU).injective
  simp only [Algebra.TensorProduct.congr_apply, idU, AlgEquiv.refl_toAlgHom]
  rw [right, Algebra.TensorProduct.map_tmul, map_one]
  apply congrArg (· ⊗ₜ[K] (1 : C.H h (Option U)))
  change _ = C.rename g _ _ _ _ (swapDoubleOption S) _
  rw [rename_divisor]
  apply divisor_eq
  rintro (_ | i) <;> rfl

/-- A rational tail wholly contained on the first side of a separating boundary
pulls back transversely with multiplicity one. Its complement on that side must
remain stable after replacing the tail by a node. Both boundary flags and all
tail labels are retained in the resulting divisor on the normalization. -/
theorem same_side (B : GluingForgetfulCompatibility F N)
    (P : PsiClasses C) (Kψ : PsiForgetFormula P) (hK : TailCompatible Kψ F N)
    (H : TailForgetCompatible C) (l : StableArity g (Option (Option M)))
    (r : StableArity h (Option U)) (k : StableArity 0 (Option T)) (e : M ⊕ T ≃ S) :
    C.separating g h S U ((StableArity.equiv (leftLabels e)).mp (l.separating k)) r
      (divisor F (ambientStable l r) k (ambientLabels e U)) =
        divisor F l k (leftLabels e) ⊗ₜ[K] (1 : C.H h (Option U)) := by
  classical
  change Restricts F l r k e
  generalize hc : Fintype.card T = n
  induction n using Nat.strong_induction_on generalizing M T S with
  | h n ih =>
    have two : 2 ≤ Fintype.card T := by
      simp only [StableArity, Nat.mul_zero, zero_add, Fintype.card_option] at k
      omega
    by_cases small : n = 2
    · let b : Bool ≃ T := Fintype.equivOfCardEq (by rw [hc, small, Fintype.card_bool])
      exact reindex F (pair F P Kψ hK H l r) b k e
    · obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card T by omega)
      let T' := {t : T // t ≠ i}
      let b : Option T' ≃ T := Equiv.optionSubtypeNe i
      have card : Fintype.card T' + 1 = n := by
        simpa only [Fintype.card_option, hc] using Fintype.card_congr b
      have k' : StableArity 0 (Option T') := by
        simp only [StableArity, Nat.mul_zero, zero_add, Fintype.card_option]
        omega
      let base := Equiv.refl (M ⊕ T')
      have h₀ : Restricts F l r k' base := ih _ (by omega) l k' base rfl
      have h₁ : Restricts F l.option r k' (leftLabels base) :=
        ih _ (by omega) l.option k' _ rfl
      exact reindex F (more F B l r k' base h₀ h₁) b k e

private theorem congr_divisor {a b : ℕ} (q : a = b) (l : StableArity a (Option M))
    (k : StableArity 0 (Option T)) (e : M ⊕ T ≃ S) :
    EvenGradedAlgebra.congr (congrArg (fun y ↦ C.H y S) q) (divisor F l k e) =
      divisor F (q ▸ l) k e := by
  subst b
  rfl

/-- If the rational tail belongs to the right component in the submitted
order, its pullback is the divisor in the second tensor factor. -/
theorem same_side_right (B : GluingForgetfulCompatibility F N)
    (P : PsiClasses C) (Kψ : PsiForgetFormula P) (hK : TailCompatible Kψ F N)
    (H : TailForgetCompatible C) (l : StableArity g (Option (Option M)))
    (r : StableArity h (Option U)) (k : StableArity 0 (Option T)) (e : M ⊕ T ≃ S) :
    C.separating h g U S r ((StableArity.equiv (leftLabels e)).mp (l.separating k))
      (divisor F (Nat.add_comm g h ▸ ambientStable l r) k
        ((ambientLabels e U).trans (Equiv.sumComm S U))) =
      (1 : C.H h (Option U)) ⊗ₜ[K] divisor F l k (leftLabels e) := by
  have eq := DFunLike.congr_fun (C.separating_swap g h S U (sideStable l k e) r)
    (divisor F (ambientStable l r) k (ambientLabels e U))
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at eq
  rw [same_side F B P Kψ hK H l r k e, Algebra.TensorProduct.comm_tmul,
    congr_divisor F (Nat.add_comm g h) (ambientStable l r) k (ambientLabels e U),
    rename_divisor F] at eq
  exact eq.symm

/-- A certified graph term on the separating boundary, including the coefficient
of the original graph. The raw transverse pullback introduces exactly one
refinement and the old coefficient multiplies that realized divisor. -/
theorem bridge_term {A W ι : Type*} [CommRing A] [Algebra ℚ A] [Fintype ι] {n : ℕ}
    (J : GiventalGraphAction.Factors n A ι W) (out : A → K) (a : S ⊕ U → W)
    (B : GluingForgetfulCompatibility F N) (P : PsiClasses C) (Kψ : PsiForgetFormula P)
    (hK : TailCompatible Kψ F N) (H : TailForgetCompatible C)
    (Z : ∀ p A, [Fintype A] → StrataRealization C p A)
    (l : StableArity g (Option (Option M))) (r : StableArity h (Option U))
    (k : StableArity 0 (Option T)) (e : M ⊕ T ≃ S)
    (ht : ((GiventalNodeFactorization.bridge (ambientStable l r) k).relabel
      (ambientLabels e U)).Compatible Z F N)
    (hl : ((GiventalNodeFactorization.bridge l k).relabel (leftLabels e)).Compatible Z F N) :
    let top := ((GiventalNodeFactorization.bridge (ambientStable l r) k).relabel
      (ambientLabels e U)).stratum
    let cut := ((GiventalNodeFactorization.bridge l k).relabel (leftLabels e)).stratum
    let w := out (J.stratumCoefficient top a)
    C.separating g h S U ((StableArity.equiv (leftLabels e)).mp (l.separating k)) r
      (w • (Z (g + h) (S ⊕ U)).map (StrataModule.basis top)) =
      w • ((Z g (Option S)).map (StrataModule.basis cut) ⊗ₜ[K] (1 : C.H h (Option U))) := by
  dsimp only
  rw [map_smul]
  apply congrArg (_ • ·)
  exact (congrArg (C.separating g h S U (sideStable l k e) r)
    (GluingExpression.map_stratum_eq_classValue Z F N _ ht)).trans
    ((same_side F B P Kψ hK H l r k e).trans (congrArg (· ⊗ₜ[K] (1 : C.H h (Option U)))
      (GluingExpression.map_stratum_eq_classValue Z F N _ hl).symm))

end AxiomaticGW.GKM.GiventalSeparatingRationalTail
