/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRationalTailNormal

/-! # Extending decorations off a rational boundary

Forgetting all but one original marking of a rational tail contracts the
tail and turns the retained marking into the attaching point. Its pullback
extends every class of the main component, including the node cotangent.
If both components are rational, the two extensions give an algebra section
on the entire tensor product of the boundary. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalRationalBoundaryLifts
open PsiBoundaryExpansion
open scoped TensorProduct

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {g h : ℕ} {S T : Type} [Fintype S] [Fintype T]

private def exchange (s : StableArity g (Option S)) (t : StableArity h (Option T)) :
    C.H (g + h) (S ⊕ T) ≃ₐ[K] C.H (h + g) (T ⊕ S) :=
  (EvenGradedAlgebra.congr (congrArg (fun k ↦ C.H k (S ⊕ T)) (Nat.add_comm g h))).trans
    (C.rename (h + g) (S ⊕ T) (T ⊕ S) ((Nat.add_comm g h) ▸ s.separating t)
      (t.separating s) (Equiv.sumComm S T))

private theorem exchange_pull (s : StableArity g (Option S)) (t : StableArity h (Option T))
    (a : C.H (g + h) (S ⊕ T)) :
    C.separating h g T S t s (exchange s t a) =
      Algebra.TensorProduct.comm K _ _ (C.separating g h S T s t a) :=
  (DFunLike.congr_fun (C.separating_swap g h S T s t) a).symm

private def ExtendsRight (C : StableCurveCohomology K) (s : StableArity g (Option S))
    (t : StableArity h (Option T)) : Prop :=
  ∃ f : C.H h (Option T) →ₐ[K] C.H (g + h) (S ⊕ T), ∀ x,
    C.separating g h S T s t (f x) = (1 : C.H g (Option S)) ⊗ₜ[K] x

private theorem transport {S' T' : Type} [Fintype S'] [Fintype T']
    (s : StableArity g (Option S)) (t : StableArity h (Option T))
    (s' : StableArity g (Option S')) (t' : StableArity h (Option T'))
    (e : S ≃ S') (b : T ≃ T') (hold : ExtendsRight C s t) : ExtendsRight C s' t' := by
  obtain ⟨f, hf⟩ := hold
  let r := C.rename h _ _ t t' b.optionCongr
  let a := C.rename (g+h) _ _ (s.separating t) (s'.separating t') (e.sumCongr b)
  refine ⟨a.toAlgHom.comp (f.comp r.symm.toAlgHom), fun x ↦ ?_⟩
  have H := DFunLike.congr_fun (C.separating_natural g h S T S' T' s t s' t' e b)
    (f (r.symm x))
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, hf, Algebra.TensorProduct.map_tmul,
    map_one] at H
  change _ = 1 ⊗ₜ[K] x
  exact H.symm.trans (congrArg ((1 : C.H g (Option S')) ⊗ₜ[K] ·) (r.apply_symm_apply x))

private theorem pair (H : TailForgetCompatible C) (s : StableArity g (Option S)) :
    ExtendsRight C tailStable s := by
  classical
  let i := (none : Option S)
  let L := {j : Option S // j ≠ i}
  let k := tailMainStable s i
  let r := C.rename g _ _ s k (Equiv.optionSubtypeNe i).symm
  let v := C.rename g _ _ (k.separating tailStable) s.option (tailLabels i)
  have localLift : ExtendsRight C tailStable k := by
    let f := (exchange (C := C) k tailStable).toAlgHom.comp
      (v.symm.toAlgHom.comp ((C.forget g _ s).comp r.symm.toAlgHom))
    refine ⟨f, fun x ↦ ?_⟩
    change C.separating _ _ _ _ _ _ (exchange k tailStable _) = _
    rw [exchange_pull]
    have hz := H g _ s i (r.symm x)
    change C.separating g 0 L Bool k tailStable (v.symm _) = r (r.symm x) ⊗ₜ[K] 1 at hz
    rw [r.apply_symm_apply] at hz
    exact (congrArg (Algebra.TensorProduct.comm K _ _) hz).trans
      (Algebra.TensorProduct.comm_tmul _ _ _)
  let e : S ≃ L := (Equiv.optionIsSomeEquiv S).symm.trans
    (Equiv.subtypeEquivRight fun _ ↦ Option.isSome_iff_ne_none)
  exact transport tailStable k tailStable s (Equiv.refl Bool) e.symm localLift

private theorem more (k : StableArity 0 (Option T)) (s : StableArity g (Option S))
    (hold : ExtendsRight C k s) : ExtendsRight C k.option s := by
  obtain ⟨f, hf⟩ := hold
  let e := C.rename (0 + g) _ _ (k.separating s).option (k.option.separating s)
    (optionSumEquivLeft T S)
  let a := C.rename 0 _ _ k.option k.option (swapDoubleOption T)
  let idS : C.H g (Option S) ≃ₐ[K] C.H g (Option S) := AlgEquiv.refl
  refine ⟨e.toAlgHom.comp ((C.forget (0+g) _ (k.separating s)).comp f), fun x ↦ ?_⟩
  apply (Algebra.TensorProduct.congr a idS).injective
  have hz := DFunLike.congr_fun (C.forget_separating_left 0 g T S k s) (f x)
  simp only [AlgHom.comp_apply, hf, Algebra.TensorProduct.map_tmul, map_one,
    AlgHom.id_apply] at hz
  simpa only [Algebra.TensorProduct.congr_apply, idS, a, e, AlgEquiv.refl_toAlgHom,
    AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply] using hz.symm

/-- Pullback after forgetting tail markings extends all classes of the main vertex
as an algebra, including decorations concentrated at its attaching flag. -/
theorem main_extension (H : TailForgetCompatible C) (k : StableArity 0 (Option T))
    (s : StableArity g (Option S)) :
    ∃ f : C.H g (Option S) →ₐ[K] C.H (0 + g) (T ⊕ S), ∀ x,
      C.separating 0 g T S k s (f x) = (1 : C.H 0 (Option T)) ⊗ₜ[K] x := by
  classical
  change ExtendsRight C k s
  generalize hc : Fintype.card T = n
  induction n using Nat.strong_induction_on generalizing T with
  | h n ih =>
    have two : 2 ≤ Fintype.card T := by
      simp only [StableArity, Nat.mul_zero, zero_add, Fintype.card_option] at k
      omega
    by_cases small : n = 2
    · exact transport tailStable s k s (Fintype.equivOfCardEq (by
        rw [Fintype.card_bool, hc, small])) (Equiv.refl _) (pair H s)
    obtain ⟨t⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card T by omega)
    let T' := {i : T // i ≠ t}
    let e : Option T' ≃ T := Equiv.optionSubtypeNe t
    have card : Fintype.card T' + 1 = n := by
      simpa only [Fintype.card_option, hc] using Fintype.card_congr e
    have k' : StableArity 0 (Option T') := by
      simp only [StableArity, Nat.mul_zero, zero_add, Fintype.card_option]
      omega
    exact transport k'.option s k s e (Equiv.refl _) (more k' s (ih _ (by omega) k' rfl))

/-- With two rational components the ordered gluing pullback admits an algebra
section on the full product cohomology. Each factor is extended independently. -/
theorem rational_section (H : TailForgetCompatible C) (s : StableArity 0 (Option S))
    (t : StableArity 0 (Option T)) :
    ∃ f : (C.H 0 (Option S) ⊗[K] C.H 0 (Option T)) →ₐ[K] C.H 0 (S ⊕ T),
      Function.RightInverse f (C.separating 0 0 S T s t) := by
  obtain ⟨a, ha⟩ := main_extension H t s
  obtain ⟨b, hb⟩ := main_extension H s t
  let left := (exchange (C := C) t s).toAlgHom.comp a
  let f := Algebra.TensorProduct.lift left b (fun _ _ ↦ Commute.all ..)
  refine ⟨f, fun z ↦ ?_⟩
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul x y =>
    change C.separating 0 0 S T s t (Algebra.TensorProduct.lift _ _ _ _) = _
    rw [Algebra.TensorProduct.lift_tmul, map_mul, hb]
    change C.separating 0 0 S T s t (exchange t s (a x)) * _ = _
    rw [exchange_pull, ha, Algebra.TensorProduct.comm_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

variable {I : StableCurveIntegration C} (F : SeparatingPushforward C I)
    {N : NonseparatingPushforward C I} (P : PsiClasses C) (B : GluingForgetfulCompatibility F N)
    (Q : PsiForgetFormula P) (hQ : TailCompatible Q F N) (H : TailForgetCompatible C)

include B Q hQ H in
/-- Self-pullback with a boundary decoration that extends to the ambient moduli space. -/
theorem self_of_mem (k : StableArity 0 (Option T)) (s : StableArity g (Option S))
    (z : C.H 0 (Option T) ⊗[K] C.H g (Option S)) (hz : z ∈ (C.separating 0 g T S k s).range) :
    C.separating 0 g T S k s (F.push 0 g T S k s z) =
      -(P.psi 0 _ k none ⊗ₜ[K] (1 : C.H g (Option S)) +
        (1 : C.H 0 (Option T)) ⊗ₜ[K] P.psi g _ s none) * z := by
  obtain ⟨a, ha⟩ := hz
  change C.separating 0 g T S k s a = z at ha
  subst z
  have hp := F.projection_formula 0 g T S k s a 1
  rw [mul_one, Algebra.TensorProduct.one_def] at hp
  rw [hp, map_mul, GiventalRationalTailNormal.self_pullback F P B Q hQ H, mul_comm]

include B Q hQ H in
/-- The decorated self-intersection formula for arbitrary classes on a rational
separating boundary, even if the two node classes are unrelated. -/
theorem rational_self (s : StableArity 0 (Option S)) (t : StableArity 0 (Option T))
    (z : C.H 0 (Option S) ⊗[K] C.H 0 (Option T)) :
    C.separating 0 0 S T s t (F.push 0 0 S T s t z) =
      -(P.psi 0 _ s none ⊗ₜ[K] (1 : C.H 0 (Option T)) +
        (1 : C.H 0 (Option S)) ⊗ₜ[K] P.psi 0 _ t none) * z := by
  obtain ⟨f, hf⟩ := rational_section H s t
  exact self_of_mem F P B Q hQ H s t z ⟨f z, hf z⟩

end AxiomaticGW.GKM.GiventalRationalBoundaryLifts
