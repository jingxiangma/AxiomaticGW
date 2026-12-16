/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GW.Descendants.DegreeZeroComparison

/-! # Ancestor comparison at arbitrary stable arity in a primitive curve class

There is at most one positive-degree rational tail. Its attaching state is the
calibration column at the chosen marking. Every other marking retains its full
combined cotangent power on the degree-zero component.
-/

@[expose] public section
namespace AxiomaticGW.RationalTailIntersection

universe u
variable {R V B : Type u} [CommRing R] [Algebra ℚ R]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    [AddCancelCommMonoid B] {D : EffectiveCurveMonoid B}
    {C : StableCurveCohomology R} {Ω : GromovWittenTheory R V B D C}
    {M : StableMapDescendants Ω} {I : StableCurveIntegration C}
    {U : UnstableDescendantConventions M I} {G : StableMapIntersection U}
    {T : StableMapStabilization G} {P : PsiClasses C}

omit [Algebra ℚ R] in
private theorem sum_remove_last {S : Type} [Fintype S] [DecidableEq S]
    (f : S → ℕ → R) (d : S → ℕ) (s : S) (m : ℕ) (hm : d s = m + 1) :
    ∑ t, ∑ k ∈ Finset.range (d t), f t k =
      (∑ t, ∑ k ∈ Finset.range (Function.update d s m t), f t k) + f s m := by
  calc
    _ = ∑ t, ((∑ k ∈ Finset.range (Function.update d s m t), f t k) +
          if t = s then f s m else 0) := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t = s
      · subst t
        rw [hm, Function.update_self, if_pos rfl, Finset.sum_range_succ]
      · rw [Function.update_of_ne ht, if_neg ht, add_zero]
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ s)]

/-- Transfer all stable-map cotangent powers to the ancestor lines. The double sum
chooses the unique positive tail marking and the power consumed by its calibration. -/
theorem primitive_markings (K : RationalTailIntersection G T P)
    {β : B} (hβ : D.positiveTailSplittings β = {(0, β)})
    {g : ℕ} {S : Type} [Fintype S] [DecidableEq S] (h : StableArity g S)
    (d e : S → ℕ) (a : S → V) :
    M.mixedInvariant P I g S h β d e a =
      Ω.ancestorInvariant P I g S h β (d + e) a +
        ∑ t, ∑ k ∈ Finset.range (d t), Ω.ancestorInvariant P I g S h 0
          (Function.update (d + e) t ((d + e) t - (k + 1)))
          (Function.update a t (U.calibrationCoefficient (k + 1) β (a t))) := by
  induction hn : ∑ t, d t using Nat.strong_induction_on generalizing d e with
  | h n ih =>
    by_cases hd : d = 0
    · subst d
      simp only [M.mixedInvariant_zero_descendant, zero_add, Pi.zero_apply, Finset.range_zero,
        Finset.sum_empty, Finset.sum_const_zero, add_zero]
    · obtain ⟨s, hs⟩ : ∃ s, d s ≠ 0 := by
        by_contra! hz
        exact hd (funext hz)
      let m := d s - 1
      have hm : m + 1 = d s := by dsimp only [m]; omega
      let d' := Function.update d s m
      let e' := Function.update e s (e s + 1)
      have hlt : ∑ t, d' t < n := by
        rw [← hn]
        apply Finset.sum_lt_sum
        · intro t _
          by_cases ht : t = s
          · subst t; simp only [d', Function.update_self]; omega
          · simp only [d', Function.update_of_ne ht, le_refl]
        · exact ⟨s, Finset.mem_univ _, by simp only [d', Function.update_self]; omega⟩
      have hsum : d' + e' = d + e := by
        funext t
        by_cases ht : t = s
        · subst t; simp only [d', e', Pi.add_apply, Function.update_self]; omega
        · simp only [d', e', Pi.add_apply, Function.update_of_ne ht]
      have hrest : Function.update d s 0 + e = Function.update (d + e) s ((d + e) s - (m + 1)) := by
        funext t
        by_cases ht : t = s
        · subst t; simp only [Pi.add_apply, Function.update_self]; omega
        · simp only [Pi.add_apply, Function.update_of_ne ht]
      let term (p : B × B) := M.mixedInvariant P I g S h p.1 (Function.update d s 0) e
        (Function.update a s (U.calibrationCoefficient (m + 1) p.2 (a s)))
      have ht : (∑ p : ↥(D.positiveTailSplittings β), term p.val) = term (0, β) := by
        rw [Finset.sum_coe_sort, hβ, Finset.sum_singleton]
      have step := K.mixed_step_at g S h s β m d e a
      change _ = M.mixedInvariant P I g S h β d' e' a +
        ∑ p : ↥(D.positiveTailSplittings β), term p.val at step
      have hself : Function.update d s (m + 1) = d := by rw [hm, Function.update_eq_self]
      rw [hself, ht] at step
      dsimp only [term] at step
      have next := ih _ hlt d' e' rfl
      rw [hsum] at next
      rw [step, next, K.mixedInvariant_zero_class, hrest, add_assoc]
      congr 1
      exact (sum_remove_last (fun t k ↦ Ω.ancestorInvariant P I g S h 0
        (Function.update (d + e) t ((d + e) t - (k + 1)))
        (Function.update a t (U.calibrationCoefficient (k + 1) β (a t)))) d s m hm.symm).symm

/-- The descendant in a primitive class is its ancestor plus one calibrated degree-zero
ancestor for every possible tail marking and cotangent power. -/
theorem descendant_primitive_markings (K : RationalTailIntersection G T P)
    {β : B} (hβ : D.positiveTailSplittings β = {(0, β)})
    {g : ℕ} {S : Type} [Fintype S] [DecidableEq S] (h : StableArity g S)
    (d : S → ℕ) (a : S → V) :
    M.invariant I g S h β d a = Ω.ancestorInvariant P I g S h β d a +
      ∑ t, ∑ k ∈ Finset.range (d t), Ω.ancestorInvariant P I g S h 0
        (Function.update d t (d t - (k + 1)))
        (Function.update a t (U.calibrationCoefficient (k + 1) β (a t))) := by
  rw [← M.mixedInvariant_zero_ancestor P]
  simpa only [add_zero] using K.primitive_markings hβ h d 0 a

end AxiomaticGW.RationalTailIntersection
