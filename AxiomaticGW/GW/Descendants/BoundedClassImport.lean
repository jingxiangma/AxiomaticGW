/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GW.Descendants.CurveClassImport

/-! # Stable descendants from a finite class window

Rational-tail reduction only reads ancestors of the original genus and arity,
curve coefficients of no greater energy, and two-point Taylor coefficients up
to the largest descendant power in the request. At a fixed curve, agreement
on any smaller family closed under taking summands also suffices.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.CurveClassCohFT
universe u
variable {R V B : Type u} [CommRing R] [Algebra ℚ R]
    [AddCommGroup V] [Module R V] [AddCancelCommMonoid B] {D : EffectiveCurveMonoid B}
    {S : Type} [DecidableEq S] {E m : ℕ} {cal qcal : ℕ → B → V →ₗ[R] V}

omit [Algebra ℚ R] in
private theorem transferPower_congr {p : B → Prop}
    (closed : ∀ b, p b → ∀ x y, x + y = b → p x ∧ p y)
    (hc : ∀ k, 0 < k → k ≤ m → ∀ b, p b → b ≠ 0 → cal k b = qcal k b)
    (s : S) {A B' : B → (S → ℕ) → (S → V) → R}
    (hn : ∀ β, p β → ∀ e a, A β e a = B' β e a)
    (k : ℕ) (hk : k ≤ m) (β : B) (hb : p β) (e : S → ℕ) (a : S → V) :
    transferPower D cal s A k β e a = transferPower D qcal s B' k β e a := by
  induction k generalizing e with
  | zero => exact hn β hb e a
  | succ k ih =>
    rw [transferPower, transferPower, ih (by omega)]
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro t _
    obtain ⟨hs, hpos⟩ := (D.mem_positiveTailSplittings _ _ _).mp t.property
    obtain ⟨hmain, htail⟩ := closed β hb _ _ hs
    rw [hc _ (Nat.succ_pos _) hk _ htail hpos, hn _ hmain]

omit [Algebra ℚ R] in
/-- Ancestor and calibration agreement on any family of curves closed under
taking summands suffices for descendant reduction at a curve in that family. -/
theorem reduceWith_congr_on {p : B → Prop} {A B' : B → (S → ℕ) → (S → V) → R}
    (closed : ∀ b, p b → ∀ x y, x + y = b → p x ∧ p y)
    (ha : ∀ β, p β → ∀ e a, A β e a = B' β e a)
    (hc : ∀ k, 0 < k → k ≤ m → ∀ b, p b → b ≠ 0 → cal k b = qcal k b)
    (marks : List S) (β : B) (hb : p β) (d e : S → ℕ) (a : S → V)
    (hd : ∀ s, d s ≤ m) :
    reduceWith D cal A marks β d e a = reduceWith D qcal B' marks β d e a := by
  induction marks generalizing β d e a with
  | nil => exact ha β hb e a
  | cons s marks ih =>
    apply transferPower_congr closed hc
    · intro b hb f v
      apply ih b hb _ f v
      intro t
      by_cases h : t = s
      · subst t
        rw [Function.update_self]
        exact Nat.zero_le _
      · rw [Function.update_of_ne h]
        exact hd t
    · exact hd s
    · exact hb

omit [Algebra ℚ R] in
/-- Curves outside the energy bound and Taylor powers above the request can be
extended arbitrarily without changing the result of descendant reduction. -/
theorem reduceWith_congr {A B' : B → (S → ℕ) → (S → V) → R}
    (ha : ∀ β ∈ D.bounded E, ∀ e a, A β e a = B' β e a)
    (hc : ∀ k, 0 < k → k ≤ m → ∀ b ∈ D.bounded E, b ≠ 0 → cal k b = qcal k b)
    (marks : List S) (β : B) (hb : β ∈ D.bounded E) (d e : S → ℕ) (a : S → V)
    (hd : ∀ s, d s ≤ m) :
    reduceWith D cal A marks β d e a = reduceWith D qcal B' marks β d e a := by
  refine reduceWith_congr_on (p := fun b ↦ b ∈ D.bounded E) ?_ ha hc marks β hb d e a hd
  intro b h x y hxy
  rw [D.mem_bounded, ← hxy, map_add] at h
  exact ⟨(D.mem_bounded E x).mpr ((Nat.le_add_right _ _).trans h),
    (D.mem_bounded E y).mpr ((Nat.le_add_left _ _).trans h)⟩

variable [Fintype S] [Module.Free R V] [Module.Finite R V] {C : StableCurveCohomology R}
    {Ω : GromovWittenTheory R V B D C} {M : StableMapDescendants Ω}
    {I : StableCurveIntegration C} {U : UnstableDescendantConventions M I}
    {G : StableMapIntersection U} {T : StableMapStabilization G} {P : PsiClasses C}

/-- A finite packet suffices for one stable descendant. Its geometric identifications
are required only for this arity, bounded curve classes and positive Taylor orders. -/
theorem descendant_eq_bounded (K : RationalTailIntersection G T P) {g : ℕ} (h : StableArity g S)
    (A : B → (S → ℕ) → (S → V) → R)
    (ha : ∀ β ∈ D.bounded E, ∀ e a, A β e a = Ω.ancestorInvariant P I g S h β e a)
    (hc : ∀ k, 0 < k → k ≤ m → ∀ b ∈ D.bounded E, b ≠ 0 →
      cal k b = U.calibrationCoefficient k b)
    (marks : List S) (β : B) (hb : β ∈ D.bounded E) (d : S → ℕ) (a : S → V)
    (hd : ∀ s, d s ≤ m) (complete : ∀ s, s ∉ marks → d s = 0) :
    M.invariant I g S h β d a = reduceWith D cal A marks β d 0 a := by
  let F := Ω.toCurveClassCohFT
  have agree : F.RealizesOnBasis Ω (Module.Free.chooseBasis R V) := fun _ _ _ _ _ _ ↦ rfl
  rw [descendant_eq_reduce agree K U.calibrationCoefficient (fun _ _ _ ↦ rfl)
    g h marks β d a complete]
  exact reduceWith_congr (cal := U.calibrationCoefficient) (m := m) (E := E)
    (fun b h' e v ↦ (ha b h' e v).symm) (fun k hp hk b h' hn ↦ (hc k hp hk b h' hn).symm)
    marks β hb d 0 a hd

end AxiomaticGW.CurveClassCohFT
