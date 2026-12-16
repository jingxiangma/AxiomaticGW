/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GW.Descendants.PrimitiveOneMarking

/-! # One marked descendant with arbitrary effective splittings

Telescope the mixed cotangent identity along a line of constant total power.
The dimension of the stable curve space bounds the number of orders of
the two-point operator independently of the curve class.
-/

public section
namespace AxiomaticGW.RationalTailIntersection

universe u
variable {R V B : Type u} [CommRing R] [Algebra ℚ R]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    [AddCancelCommMonoid B] {D : EffectiveCurveMonoid B}
    {C : StableCurveCohomology R} {Ω : GromovWittenTheory R V B D C}
    {M : StableMapDescendants Ω} {I : StableCurveIntegration C}
    {U : UnstableDescendantConventions M I} {G : StableMapIntersection U}
    {T : StableMapStabilization G} {P : PsiClasses C}

/-- For each retained order `k+1`, sum over the ordered splittings with
positive tail on the right. The main component may itself have positive degree. -/
theorem descendant_one_marking_bounded (K : RationalTailIntersection G T P)
    {g : ℕ} (h : StableArity g (Fin 1)) (β : B) (r : ℕ) (a : V) :
    M.invariant I g (Fin 1) h β (fun _ ↦ r) (fun _ ↦ a) =
      Ω.ancestorInvariant P I g (Fin 1) h β (fun _ ↦ r) (fun _ ↦ a) +
        ∑ k ∈ Finset.Ico (r - (StableArity.dimension g (Fin 1) + 1)) r,
          ∑ b ∈ D.positiveTailSplittings β,
            Ω.ancestorInvariant P I g (Fin 1) h b.1 (fun _ ↦ r-1-k)
              (fun _ ↦ U.calibrationCoefficient (k+1) b.2 a) := by
  let f (k : ℕ) := M.mixedInvariant P I g (Fin 1) h β
    (fun _ ↦ k) (fun _ ↦ r-k) (fun _ ↦ a)
  have last : f r = M.invariant I g (Fin 1) h β (fun _ ↦ r) (fun _ ↦ a) := by
    rw [show f r = M.mixedInvariant P I g (Fin 1) h β (fun _ ↦ r) 0 (fun _ ↦ a) by
      simp only [f, Nat.sub_self, Pi.zero_def], M.mixedInvariant_zero_ancestor]
  have first : f 0 = Ω.ancestorInvariant P I g (Fin 1) h β (fun _ ↦ r) (fun _ ↦ a) :=
    congrArg (· (fun _ ↦ a)) (M.mixedInvariant_zero_descendant P I g (Fin 1) h β (fun _ ↦ r))
  rw [← last, Finset.eq_sum_range_sub f r, first]
  congr 1
  let tail (k : ℕ) (b : B × B) := Ω.ancestorInvariant P I g (Fin 1) h b.1
    (fun _ ↦ r-1-k) (fun _ ↦ U.calibrationCoefficient (k+1) b.2 a)
  trans ∑ k ∈ Finset.range r, ∑ b ∈ D.positiveTailSplittings β, tail k b
  · apply Finset.sum_congr rfl
    intro k hk
    have lt := Finset.mem_range.mp hk
    have step := K.mixed_step_at g (Fin 1) h 0 β k (fun _ ↦ 0) (fun _ ↦ r-1-k) (fun _ ↦ a)
    simp only [Function.update_eq_const_of_subsingleton,
      show r-1-k+1 = r-k by omega] at step
    change _ = _ + ∑ b : ↥(D.positiveTailSplittings β),
      M.mixedInvariant P I g (Fin 1) h b.val.1 0 (fun _ ↦ r-1-k)
        (fun _ ↦ U.calibrationCoefficient (k+1) b.val.2 a) at step
    simp only [M.mixedInvariant_zero_descendant] at step
    rw [show f (k+1) = f k + ∑ b : ↥(D.positiveTailSplittings β), tail k b.val by
      dsimp only [f]
      rw [show r-(k+1) = r-1-k by omega]
      exact step, add_sub_cancel_left, Finset.sum_coe_sort]
  · symm
    apply Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
    intro k hk hout
    rw [Finset.mem_range] at hk
    simp only [Finset.mem_Ico, hk, and_true, not_le] at hout
    apply Finset.sum_eq_zero
    intro b _
    apply one_marking_ancestor_vanish
    omega

end AxiomaticGW.RationalTailIntersection
