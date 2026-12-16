/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GW.Descendants.PrimitiveMarkings

/-! # Cotangent dimension bounds for descendants in a primitive curve class

One positive tail can lower the cotangent power at a single marking.
The total power left at the other markings bounds the possible tail columns.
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
    {g : ℕ} {S : Type} [Fintype S]

/-- An ancestor vanishes once the cotangent monomial itself exceeds the curve dimension. -/
theorem ancestor_vanish_of_total (Ω : GromovWittenTheory R V B D C) (P : PsiClasses C)
    (I : StableCurveIntegration C) (h : StableArity g S) (β : B) (d : S → ℕ) (a : S → V)
    (hd : StableArity.dimension g S < ∑ s, d s) : Ω.ancestorInvariant P I g S h β d a = 0 := by
  have hz := C.eq_zero_of_dimension_lt g S h _ _ (P.monomial_degree g S h d) hd
  rw [Ω.ancestorInvariant_apply, hz, mul_zero, map_zero]

variable [DecidableEq S]

/-- Each marking in a primitive descendant uses only the interval of columns on which
the remaining cotangent powers can fit on the stabilized curve. -/
theorem descendant_primitive_markings_bounded (K : RationalTailIntersection G T P)
    {β : B} (hβ : D.positiveTailSplittings β = {(0, β)}) (h : StableArity g S)
    (d : S → ℕ) (a : S → V) :
    M.invariant I g S h β d a = Ω.ancestorInvariant P I g S h β d a +
      ∑ t, ∑ k ∈ Finset.Ico ((∑ s, d s) - (StableArity.dimension g S + 1)) (d t),
        Ω.ancestorInvariant P I g S h 0 (Function.update d t (d t - (k + 1)))
          (Function.update a t (U.calibrationCoefficient (k + 1) β (a t))) := by
  rw [K.descendant_primitive_markings hβ h d a]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  symm
  apply Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
  intro k hk hout
  have hk' := Finset.mem_range.mp hk
  simp only [Finset.mem_Ico, hk', and_true, not_le] at hout
  apply ancestor_vanish_of_total
  rw [Finset.sum_update_of_mem (Finset.mem_univ t) d, Finset.sdiff_singleton_eq_erase]
  have hs := Finset.add_sum_erase Finset.univ d (Finset.mem_univ t)
  omega

/-- If every possible attaching marking leaves too much cotangent degree at the
other markings, the complete stable-map descendant vanishes in the full coefficient ring. -/
theorem descendant_primitive_vanish_of_complements [Nonempty S]
    (K : RationalTailIntersection G T P) {β : B} (hβ : D.positiveTailSplittings β = {(0, β)})
    (h : StableArity g S) (d : S → ℕ) (a : S → V)
    (hd : ∀ t, StableArity.dimension g S < ∑ s ∈ Finset.univ.erase t, d s) :
    M.invariant I g S h β d a = 0 := by
  have bound (t : S) : d t ≤ (∑ s, d s) - (StableArity.dimension g S + 1) := by
    have hsum := Finset.add_sum_erase Finset.univ d (Finset.mem_univ t)
    have ht := hd t
    omega
  have htotal : StableArity.dimension g S < ∑ s, d s := by
    obtain ⟨t⟩ := ‹Nonempty S›
    have hsum := Finset.add_sum_erase Finset.univ d (Finset.mem_univ t)
    have ht := hd t
    omega
  rw [K.descendant_primitive_markings_bounded hβ h d a,
    ancestor_vanish_of_total Ω P I h β d a htotal]
  simp only [Finset.Ico_eq_empty_of_le (bound _), Finset.sum_empty, Finset.sum_const_zero, add_zero]

end AxiomaticGW.RationalTailIntersection
