/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GW.Descendants.MixedComparison

/-! # All powers at one marking in a primitive effective class

If the only positive rational tail carries the entire class, moving a power
onto the ancestor line leaves a class-zero ancestor whenever a tail appears.
Iteration gives one primitive ancestor and a finite sum of two-point columns.
The result applies in particular to the elliptic and genus-two one-marked bases.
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

private theorem update_one_marking {W : Type*} (v w : W) :
    Function.update (fun _ : Fin 1 ↦ v) 0 w = fun _ ↦ w := by
  funext j
  rw [Subsingleton.elim j 0, Function.update_self]

/-- The mixed cotangent step has exactly one boundary contribution. -/
theorem primitive_one_marking_step (K : RationalTailIntersection G T P)
    {β : B} (hβ : D.positiveTailSplittings β = {(0, β)})
    {g : ℕ} (h : StableArity g (Fin 1)) (r s : ℕ) (a : V) :
    M.mixedInvariant P I g (Fin 1) h β (fun _ ↦ r+1) (fun _ ↦ s) (fun _ ↦ a) =
      M.mixedInvariant P I g (Fin 1) h β (fun _ ↦ r) (fun _ ↦ s+1) (fun _ ↦ a) +
        Ω.ancestorInvariant P I g (Fin 1) h 0 (fun _ ↦ s)
          (fun _ ↦ U.calibrationCoefficient (r+1) β a) := by
  have hs := K.mixed_step_at g (Fin 1) h 0 β r (fun _ ↦ 0) (fun _ ↦ s) (fun _ ↦ a)
  simp only [update_one_marking] at hs
  let f (b : B × B) := Ω.ancestorInvariant P I g (Fin 1) h b.1 (fun _ ↦ s)
    (fun _ ↦ U.calibrationCoefficient (r+1) b.2 a)
  have he : (∑ b : ↥(D.positiveTailSplittings β), f b.val) = f (0, β) := by
    rw [Finset.sum_coe_sort, hβ, Finset.sum_singleton]
  change _ = _ + ∑ b : ↥(D.positiveTailSplittings β),
    M.mixedInvariant P I g (Fin 1) h b.val.1 0 (fun _ ↦ s)
      (fun _ ↦ U.calibrationCoefficient (r+1) b.val.2 a) at hs
  simp only [M.mixedInvariant_zero_descendant] at hs
  exact hs.trans (congrArg (_ + ·) he)

/-- The term indexed by k attaches the positive two-point column of power k+1,
and leaves r-1-k of the transferred powers on the zero-class main component. -/
theorem primitive_one_marking (K : RationalTailIntersection G T P)
    {β : B} (hβ : D.positiveTailSplittings β = {(0, β)})
    {g : ℕ} (h : StableArity g (Fin 1)) (r s : ℕ) (a : V) :
    M.mixedInvariant P I g (Fin 1) h β (fun _ ↦ r) (fun _ ↦ s) (fun _ ↦ a) =
      Ω.ancestorInvariant P I g (Fin 1) h β (fun _ ↦ r+s) (fun _ ↦ a) +
        ∑ k ∈ Finset.range r, Ω.ancestorInvariant P I g (Fin 1) h 0
          (fun _ ↦ s + (r-1-k)) (fun _ ↦ U.calibrationCoefficient (k+1) β a) := by
  induction r generalizing s with
  | zero =>
    change M.mixedInvariant P I g (Fin 1) h β 0 _ _ = _
    rw [M.mixedInvariant_zero_descendant, Nat.zero_add, Finset.range_zero, Finset.sum_empty,
      add_zero]
  | succ r ih =>
    rw [K.primitive_one_marking_step hβ h r s a, ih, Finset.sum_range_succ]
    conv_rhs => rw [← add_assoc]
    have hp : r + (s+1) = r+1+s := by omega
    rw [hp]
    congr 1
    · congr 1
      apply Finset.sum_congr rfl
      intro k hk
      have he : s+1+(r-1-k) = s+(r+1-1-k) := by
        have := Finset.mem_range.mp hk
        omega
      rw [he]
    · simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.add_zero]

/-- A stable-map descendant in a primitive class uses only one positive ancestor
and the declared class-zero ancestors and calibration columns. -/
theorem descendant_primitive_one_marking (K : RationalTailIntersection G T P)
    {β : B} (hβ : D.positiveTailSplittings β = {(0, β)})
    {g : ℕ} (h : StableArity g (Fin 1)) (r : ℕ) (a : V) :
    M.invariant I g (Fin 1) h β (fun _ ↦ r) (fun _ ↦ a) =
      Ω.ancestorInvariant P I g (Fin 1) h β (fun _ ↦ r) (fun _ ↦ a) +
        ∑ k ∈ Finset.range r, Ω.ancestorInvariant P I g (Fin 1) h 0
          (fun _ ↦ r-1-k) (fun _ ↦ U.calibrationCoefficient (k+1) β a) := by
  rw [← M.mixedInvariant_zero_ancestor P, Pi.zero_def (ι := Fin 1) (M := fun _ ↦ ℕ)]
  simpa only [Nat.add_zero, Nat.zero_add] using K.primitive_one_marking hβ h r 0 a

/-- A single ancestor cotangent exponent above the dimension kills the entire insertion,
even when the surface class has several homogeneous components. -/
theorem one_marking_ancestor_vanish (Ω : GromovWittenTheory R V B D C)
    (P : PsiClasses C) (I : StableCurveIntegration C) {g : ℕ} (h : StableArity g (Fin 1))
    (β : B) (n : ℕ) (a : V) (hn : StableArity.dimension g (Fin 1) < n) :
    Ω.ancestorInvariant P I g (Fin 1) h β (fun _ ↦ n) (fun _ ↦ a) = 0 := by
  have hz := C.eq_zero_of_dimension_lt g (Fin 1) h n (P.monomial g (Fin 1) h (fun _ ↦ n))
    (by simpa only [Fin.sum_univ_one] using P.monomial_degree g (Fin 1) h (fun _ ↦ n)) hn
  rw [Ω.ancestorInvariant_apply, hz, mul_zero, map_zero]

/-- Regardless of the descendant exponent, the number of two-point columns needed is
at most the dimension of the one-marked curve space plus one. -/
theorem descendant_primitive_one_marking_bounded (K : RationalTailIntersection G T P)
    {β : B} (hβ : D.positiveTailSplittings β = {(0, β)})
    {g : ℕ} (h : StableArity g (Fin 1)) (r : ℕ) (a : V) :
    M.invariant I g (Fin 1) h β (fun _ ↦ r) (fun _ ↦ a) =
      Ω.ancestorInvariant P I g (Fin 1) h β (fun _ ↦ r) (fun _ ↦ a) +
        ∑ k ∈ Finset.Ico (r - (StableArity.dimension g (Fin 1) + 1)) r,
          Ω.ancestorInvariant P I g (Fin 1) h 0 (fun _ ↦ r-1-k)
            (fun _ ↦ U.calibrationCoefficient (k+1) β a) := by
  rw [K.descendant_primitive_one_marking hβ h r a]
  congr 1
  symm
  apply Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
  intro k hk hout
  rw [Finset.mem_range] at hk
  simp only [Finset.mem_Ico, hk, and_true, not_le] at hout
  apply one_marking_ancestor_vanish
  omega

/-- At genus one every exponent m+2 has only two surviving zero-class main components.
Their cotangent powers are respectively one and zero. -/
theorem elliptic_high_descendant (K : RationalTailIntersection G T P)
    {β : B} (hβ : D.positiveTailSplittings β = {(0, β)})
    (h : StableArity 1 (Fin 1)) (m : ℕ) (a : V) :
    M.invariant I 1 (Fin 1) h β (fun _ ↦ m+2) (fun _ ↦ a) =
      Ω.ancestorInvariant P I 1 (Fin 1) h 0 (fun _ ↦ 1)
          (fun _ ↦ U.calibrationCoefficient (m+1) β a) +
        Ω.ancestorInvariant P I 1 (Fin 1) h 0 (fun _ ↦ 0)
          (fun _ ↦ U.calibrationCoefficient (m+2) β a) := by
  have hdim : StableArity.dimension 1 (Fin 1) = 1 := by decide
  rw [K.descendant_primitive_one_marking_bounded hβ h,
    one_marking_ancestor_vanish Ω P I h β (m+2) a (by rw [hdim]; omega), zero_add, hdim]
  simp only [Nat.reduceAdd, Nat.add_sub_cancel]
  rw [Finset.sum_Ico_succ_top (by omega : m ≤ m+1), Finset.sum_Ico_succ_top (by omega : m ≤ m)]
  simp only [Finset.Ico_self, Finset.sum_empty, zero_add]
  have h1 : m+2-1-m = 1 := by omega
  have h0 : m+2-1-(m+1) = 0 := by omega
  rw [h1, h0]

end AxiomaticGW.RationalTailIntersection
