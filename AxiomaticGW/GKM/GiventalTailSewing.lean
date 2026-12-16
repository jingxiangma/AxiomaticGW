/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalUnitBoundary

/-! # Pulling collision strata back to a separating boundary

The divisor carrying a new marking and an old marking on a three-point tail
is the difference of two cotangent classes. This computes its actual pullback
along any other such section, and along a separating gluing for which forgetting
the new marking leaves its component stable. In the latter case the compatible
refinement is the corresponding section on the component that carries both
marks, with multiplicity one. A decoration on the main component is arbitrary.
-/

@[expose] public noncomputable section

namespace AxiomaticGW.GKM.GiventalTailSewing
open PsiBoundaryExpansion
open scoped TensorProduct

universe u
variable {K : Type u} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C} (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C) (Q : PsiForgetFormula P)
    (B : TailCompatible Q F N) (H : TailForgetCompatible C)

include B in
private theorem tail_eq_sub {g : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    (st : StableArity g S) (s : S) :
    tailPush F st s 1 =
      P.psi g (Option S) st.option (some s) - C.forget g S st (P.psi g S st s) := by
  rw [forget_psi_eq F N P Q B]
  abel

include H in
private theorem tail_eq_mul {g : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    (st : StableArity g S) (s : S) (a : C.H g S) :
    tailPush F st s a = C.forget g S st a * tailPush F st s 1 := by
  rw [forget_mul_tailPush F H, mul_one]

include B H in
/-- Distinct collision sections are disjoint. The coincident section contributes
the negative attaching cotangent of the main component against any decoration. -/
theorem section_pullback {g : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    (st : StableArity g S) (s t : S) (a : C.H g S) :
    tailRestriction C st s (tailPush F st t a) =
      if t = s then
        C.rename g S (Option {i : S // i ≠ s}) st (tailMainStable st s)
          (Equiv.optionSubtypeNe s).symm (-(a * P.psi g S st s)) ⊗ₜ[K] (1 : C.H 0 (Option Bool))
      else 0 := by
  rw [tail_eq_mul F H, tail_eq_sub F N P Q B, map_mul, map_sub, H, H]
  by_cases ht : t = s
  · subst t
    rw [if_pos rfl, tailRestriction_psi_self, zero_sub, map_neg, map_mul,
      ← TensorProduct.neg_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_neg]
  · rw [if_neg ht, tailRestriction_psi_ne P st s t ht, sub_self, mul_zero]

section Separating
variable {g h : ℕ} {S T : Type} [Fintype S] [Fintype T]
    (s : StableArity g (Option S)) (t : StableArity h (Option T))

/-- Ordered boundary restriction with the newly added marking on the left.
The left factor uses the forgetful ordering: new mark, node, original marks. -/
def leftRestriction (C : StableCurveCohomology K) :
    C.H (g + h) (Option (S ⊕ T)) →ₐ[K] C.H g (Option (Option S)) ⊗[K] C.H h (Option T) :=
  (Algebra.TensorProduct.map (C.rename g _ _ s.option s.option (swapDoubleOption S)).toAlgHom
    (AlgHom.id K _)).comp ((C.separating g h (Option S) T s.option t).comp
      (C.rename (g + h) _ _ (s.separating t).option (s.option.separating t)
        (optionSumEquivLeft S T)).toAlgHom)

private theorem left_forget (a : C.H (g + h) (S ⊕ T)) :
    leftRestriction s t C (C.forget (g + h) _ (s.separating t) a) =
      Algebra.TensorProduct.map (C.forget g _ s) (AlgHom.id K _)
        (C.separating g h S T s t a) := by
  exact (DFunLike.congr_fun (C.forget_separating_left g h S T s t) a).symm

private theorem left_psi (i : S) :
    leftRestriction s t C (P.psi (g + h) _ (s.separating t).option (some (Sum.inl i))) =
      P.psi g _ s.option (some (some i)) ⊗ₜ[K] (1 : C.H h (Option T)) := by
  simp only [leftRestriction, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, P.rename_psi]
  change Algebra.TensorProduct.map _ _ (C.separating g h (Option S) T s.option t
    (P.psi (g + h) _ (s.option.separating t) (Sum.inl (some i)))) = _
  rw [P.separating_psi_left, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
    P.rename_psi, map_one]
  rfl

private theorem right_psi (j : T) :
    leftRestriction s t C (P.psi (g + h) _ (s.separating t).option (some (Sum.inr j))) =
      (1 : C.H g (Option (Option S))) ⊗ₜ[K] P.psi h _ t (some j) := by
  simp only [leftRestriction, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, P.rename_psi]
  change Algebra.TensorProduct.map _ _ (C.separating g h (Option S) T s.option t
    (P.psi (g + h) _ (s.option.separating t) (Sum.inr j))) = _
  rw [P.separating_psi_right, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]

variable [DecidableEq S] [DecidableEq T]
include B H in
/-- If the old marking is on the same component as the new one, there is one
transverse refinement. Its divisor is the actual section on the left factor. -/
theorem separating_same_side (i : S) (a : C.H (g + h) (S ⊕ T)) :
    leftRestriction s t C (tailPush F (s.separating t) (.inl i) a) =
      Algebra.TensorProduct.map (C.forget g _ s) (AlgHom.id K _) (C.separating g h S T s t a) *
        (tailPush F s (some i) 1 ⊗ₜ[K] (1 : C.H h (Option T))) := by
  rw [tail_eq_mul F H, map_mul, left_forget]
  congr 1
  rw [tail_eq_sub F N P Q B, map_sub, left_psi, left_forget, P.separating_psi_left,
    Algebra.TensorProduct.map_tmul, map_one, tail_eq_sub F N P Q B, TensorProduct.sub_tmul]

include B H in
/-- When the old and new markings are on opposite stable components, the two
divisors have no common refinement. The pullback vanishes for every decoration. -/
theorem separating_opposite_side (j : T) (a : C.H (g + h) (S ⊕ T)) :
    leftRestriction s t C (tailPush F (s.separating t) (.inr j) a) = 0 := by
  rw [tail_eq_mul F H, map_mul, tail_eq_sub F N P Q B, map_sub, right_psi,
    left_forget, left_forget,
    P.separating_psi_right, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
    sub_self, mul_zero]

end Separating

section Graph
open GiventalGraphAction TautologicalStratum
variable {n : ℕ} {A W ι : Type*} [CommRing A] [Algebra ℚ A] [Fintype ι]
  (J : Factors n A ι W) (out : A → K)

private theorem on_tail {g : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    (st : StableArity g S) (s i : S) :
    (tailExpression g S st s).graph.graph.legVertex (some i) =
      (tailExpression g S st s).graph.graph.legVertex none ↔ i = s := by
  change Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1)
    (if hi : i = s then .inr false else .inl ⟨i, hi⟩ : {x : S // x ≠ s} ⊕ Bool) = 1 ↔ i = s
  by_cases hi : i = s
  · rw [dif_pos hi, Sum.elim_inr]; exact iff_of_true rfl hi
  · rw [dif_neg hi, Sum.elim_inl]; exact iff_of_false (by decide) hi

/-- The new label identifies the tail even if the two genera coincide. Thus
different retained markings give distinct divisor orbits in the graph sum. -/
theorem tail_injective {g : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    (st : StableArity g S) : Function.Injective (fun i ↦ (tailExpression g S st i).stratum) := by
  intro s t he
  obtain ⟨φ⟩ := Quotient.eq.mp he
  apply (on_tail st t s).mp
  exact (φ.graphIso.legVertex_comm (some s)).symm.trans
    ((congrArg φ.graphIso.vertexEquiv ((on_tail st s s).mpr rfl)).trans
      (φ.graphIso.legVertex_comm none))

/-- The subset of the labelled stratum enumerator used in the collision sector. -/
def collisionStrata {g : ℕ} {S : Type} [Fintype S] [DecidableEq S] (st : StableArity g S) :
    Finset (TautologicalStratum g (Option S)) :=
  Finset.univ.map ⟨fun i ↦ (tailExpression g S st i).stratum, tail_injective st⟩

/-- Contribution of the collision divisors involving the distinguished new label.
Each coefficient is taken from the full labelled graph in the original packet. -/
def collisionSector {g : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    (st : StableArity g S) (Z : StrataRealization C g (Option S)) (a : Option S → W) :
    C.H g (Option S) :=
  ∑ i, out (J.stratumCoefficient (tailExpression g S st i).stratum a) •
    Z.map (StrataModule.basis (tailExpression g S st i).stratum)

/-- Removing exactly these orbits leaves the complementary part of the original
finite graph class. This uses the packet's own automorphism-normalized coefficients. -/
theorem graphClass_split {g : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    (st : StableArity g S) (hn : 1 ≤ n) (Z : StrataRealization C g (Option S)) (a : Option S → W) :
    J.graphClass out g Z a = collisionSector J out st Z a +
      ∑ x ∈ boundedStrata (Option S) g n \ collisionStrata st,
        out (J.stratumCoefficient x a) • Z.map (StrataModule.basis x) := by
  have sub : collisionStrata st ⊆ boundedStrata (Option S) g n := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    apply (mem_boundedStrata _ _ _ _).mpr
    simpa only [Function.Embedding.coeFn_mk, tailExpression, GluingExpression.stratum_relabel,
      GluingExpression.stratum_separating, GluingExpression.stratum_fundamental,
      relabel_codimension, separating_codimension, fundamental_codimension, zero_add] using hn
  let w := fun x : TautologicalStratum g (Option S) ↦
    out (J.stratumCoefficient x a) • Z.map (StrataModule.basis x)
  have hw : J.graphClass out g Z a = ∑ x ∈ boundedStrata (Option S) g n, w x := by
    unfold Factors.graphClass
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext x
    simp only [mem_boundedStrata]
  have hc : ∑ x ∈ collisionStrata st, w x = collisionSector J out st Z a := by
    rw [collisionStrata, Finset.sum_map]
    rfl
  rw [hw, ← Finset.sum_sdiff (f := w) sub, hc, add_comm]

variable (Z : ∀ g S, [Fintype S] → StrataRealization C g S)
include B H in
/-- Restrict the whole collision sector to a specified section. Exactly its own
graph supplies an excess term, with the coefficient of that labelled graph. -/
theorem section_sector {g : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    (st : StableArity g S) (a : Option S → W) (s : S)
    (compatible : ∀ i, (tailExpression g S st i).Compatible Z F N) :
    tailRestriction C st s (collisionSector J out st (Z g (Option S)) a) =
      out (J.stratumCoefficient (tailExpression g S st s).stratum a) •
        (C.rename g S (Option {i : S // i ≠ s}) st (tailMainStable st s)
          (Equiv.optionSubtypeNe s).symm (-(P.psi g S st s)) ⊗ₜ[K] (1 : C.H 0 (Option Bool))) := by
  rw [collisionSector, map_sum, Finset.sum_eq_single s]
  · rw [map_smul, GluingExpression.map_stratum_eq_classValue Z F N _ (compatible s),
      ← tailPush_one F N, section_pullback F N P Q B H, if_pos rfl, one_mul]
  · intro i _ hi
    rw [map_smul, GluingExpression.map_stratum_eq_classValue Z F N _ (compatible i),
      ← tailPush_one F N, section_pullback F N P Q B H, if_neg hi, smul_zero]
  · intro hs
    exact (hs (Finset.mem_univ _)).elim

include B H in
/-- The transverse part from the collision sector is a sum over old labels on
the component carrying the new mark, with their original GKM coefficients. -/
theorem separating_sector {g h : ℕ} {S T : Type} [Fintype S] [Fintype T]
    [DecidableEq S] [DecidableEq T] (s : StableArity g (Option S))
    (t : StableArity h (Option T)) (a : Option (S ⊕ T) → W)
    (compatible : ∀ i, (tailExpression (g + h) (S ⊕ T) (s.separating t) i).Compatible Z F N) :
    leftRestriction s t C
      (collisionSector J out (s.separating t) (Z (g + h) (Option (S ⊕ T))) a) =
      ∑ i : S, out (J.stratumCoefficient (tailExpression (g + h) (S ⊕ T) (s.separating t)
        (.inl i)).stratum a) • (tailPush F s (some i) 1 ⊗ₜ[K] (1 : C.H h (Option T))) := by
  rw [collisionSector, map_sum, Fintype.sum_sum_type]
  simp only [map_smul,
    GluingExpression.map_stratum_eq_classValue Z F N _ (compatible _), ← tailPush_one F N,
    separating_same_side F N P Q B H, separating_opposite_side F N P Q B H, map_one,
    one_mul, smul_zero, Finset.sum_const_zero, add_zero]

end Graph

end AxiomaticGW.GKM.GiventalTailSewing

