/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.F1InteriorFrame
public import AxiomaticGW.Coefficients.TermSupport
public import AxiomaticGW.Surfaces.GenusTwoAncestorCertificate

/-! # Exact leading term and proper rational tails for the F₁ interior pairs

The mixed transfer has coefficient one at the original unordered ancestor.
All other terms arise either from a cut at marking 1 alone, or a cut at
marking 0 followed by the full transfer at marking 1. The latter includes
simultaneous tails. Each term retains the actual main class and both
markings. A finite ancestor certificate can discharge the arithmetic.
-/

@[expose] public section
namespace AxiomaticGW.GKM.F1Interior
open SurfaceGenusTwo SurfaceDescendant SurfaceGenusTwoBlowupDescendants
open F1PlaneLine (X)

/-- The part of a transfer which cuts a positive tail at the indicated marking. -/
def tailsAt (s : Fin 2) (next : X.Curve → (Fin 2 → ℕ) → (Fin 2 → SurfaceBasisLabel X) →
    RationalTerms (SurfaceAncestorKey X)) :
    ℕ → X.Curve → (Fin 2 → ℕ) → (Fin 2 → SurfaceBasisLabel X) →
      RationalTerms (SurfaceAncestorKey X)
  | 0, _, _, _ => 0
  | m+1, c, e, a =>
      tailsAt s next m c (Function.update e s (e s + 1)) a +
        ∑ p ∈ X.positiveTailSplittings c, ∑ b : SurfaceBasisLabel X,
          RationalTerms.scale (reconstructedCalibrationMatrix X (m+1) p.2 b (a s))
            (next p.1 e (Function.update a s b))

private theorem split_mark (s : Fin 2)
    (next : X.Curve → (Fin 2 → ℕ) → (Fin 2 → SurfaceBasisLabel X) →
      RationalTerms (SurfaceAncestorKey X))
    (m : ℕ) (c : X.Curve) (e : Fin 2 → ℕ) (a : Fin 2 → SurfaceBasisLabel X) :
    transferMark s next m c e a =
      next c (Function.update e s (e s + m)) a + tailsAt s next m c e a := by
  induction m generalizing e with
  | zero => simp only [transferMark, tailsAt, Function.update_eq_self, add_zero]
  | succ m ih =>
    have h : e s + 1 + m = e s + m.succ := by omega
    rw [transferMark, tailsAt, ih, Function.update_self, Function.update_idem, h, add_assoc]

/-- Terminal main-component term after both markings have been transferred. -/
def mainTerm (c : X.Curve) (e : Fin 2 → ℕ) (a : Fin 2 → SurfaceBasisLabel X) :
    RationalTerms (SurfaceAncestorKey X) :=
  RationalTerms.term 1 {SurfaceAncestorKey.ofLabels 2 (Fin 2) (by norm_num [StableArity]) c e a}

theorem mainTerm_eq (c : X.Curve) (e : Fin 2 → ℕ) (a : Fin 2 → SurfaceBasisLabel X) :
    mainTerm c e a = RationalTerms.term 1 {pairKey c ⟨a 0, e 0⟩ ⟨a 1, e 1⟩} := by
  have h : SurfaceAncestorKey.ofLabels 2 (Fin 2) (by norm_num [StableArity]) c e a =
      pairKey c ⟨a 0, e 0⟩ ⟨a 1, e 1⟩ := by
    apply (SurfaceAncestorKey.eq_iff _ _).mpr
    refine ⟨rfl, rfl, ?_⟩
    change (Finset.univ : Finset (Fin 2)).val.map _ = _
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
    rfl
  rw [mainTerm, h]

/-- Positive-tail correction, including cuts at both markings in transfer order. -/
def properTails (i : Fin 239) : RationalTerms (SurfaceAncestorKey X) :=
  let a := first i
  let b := second i
  let l := ![a.label, b.label]
  tailsAt 1 mainTerm b.psi (curve i) (Function.update 0 (0 : Fin 2) a.psi) l +
    tailsAt 0 (transferMark 1 mainTerm b.psi) a.psi (curve i) 0 l

/-- Equality of the full signed terms before specializing the ancestor variables. -/
theorem transfer (i : Fin 239) : pairMixed (curve i) (first i) (second i) =
    RationalTerms.term 1 {leading i} + properTails i := by
  change transferMark 0 (transferMark 1 mainTerm (second i).psi) (first i).psi (curve i) 0
    ![(first i).label, (second i).label] = _
  rw [split_mark, split_mark, mainTerm_eq, add_assoc]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [Function.update_self, Function.update_of_ne h01,
    Function.update_of_ne h01.symm, Pi.zero_apply, Nat.zero_add]
  rfl

private def mainSupport (next : X.Curve → (Fin 2 → ℕ) → (Fin 2 → SurfaceBasisLabel X) →
    RationalTerms (SurfaceAncestorKey X)) : Prop :=
  ∀ c e a, ∀ t ∈ next c e a, ∃ (b : X.Curve) (x y : SurfaceInsertion X) (d : X.Curve),
      t.2 = {pairKey b x y} ∧ b + d = c

private theorem tailsAt_support {next : X.Curve → (Fin 2 → ℕ) → (Fin 2 → SurfaceBasisLabel X) →
    RationalTerms (SurfaceAncestorKey X)} (h : mainSupport next)
    (s : Fin 2) (n : ℕ) (c : X.Curve) (e : Fin 2 → ℕ) (a : Fin 2 → SurfaceBasisLabel X)
    {t : ℚ × Multiset (SurfaceAncestorKey X)} (ht : t ∈ tailsAt s next n c e a) :
    ∃ (b : X.Curve) (x y : SurfaceInsertion X) (d : X.Curve),
      t.2 = {pairKey b x y} ∧ b + d = c ∧
      X.effective.energy b < X.effective.energy c := by
  induction n generalizing e with
  | zero => rw [tailsAt] at ht; exact (Multiset.notMem_zero _ ht).elim
  | succ n ih =>
    rw [tailsAt] at ht
    rcases Multiset.mem_add.mp ht with ht | ht
    · exact ih _ ht
    obtain ⟨p, hp, ht⟩ := Multiset.mem_sum.mp ht
    obtain ⟨l, _, ht⟩ := Multiset.mem_sum.mp ht
    obtain ⟨_, u, hu, rfl⟩ := RationalTerms.mem_scale.mp ht
    obtain ⟨b, x, y, d, hm, hd⟩ := h p.1 e (Function.update a s l) u hu
    rw [X.positiveTailSplittings_eq, X.effective.mem_positiveTailSplittings] at hp
    refine ⟨b, x, y, d + p.2, hm, by rw [← add_assoc, hd, hp.1], ?_⟩
    have he := congrArg X.effective.energy hp.1
    have he' := congrArg X.effective.energy hd
    rw [map_add] at he he'
    have hn := (X.effective.energy_eq_zero_iff p.2).not.mpr hp.2
    omega

private theorem mainTerm_support : mainSupport mainTerm := by
  intro c e a t ht
  rw [mainTerm_eq] at ht
  obtain ⟨_, rfl⟩ := RationalTerms.mem_term.mp ht
  exact ⟨c, ⟨a 0, e 0⟩, ⟨a 1, e 1⟩, 0, rfl, add_zero _⟩

private theorem second_support (m : ℕ) : mainSupport (transferMark 1 mainTerm m) := by
  intro c e a t ht
  rw [split_mark] at ht
  rcases Multiset.mem_add.mp ht with ht | ht
  · exact mainTerm_support _ _ _ _ ht
  · obtain ⟨b, x, y, d, hm, hd, _⟩ := tailsAt_support mainTerm_support 1 m c e a ht
    exact ⟨b, x, y, d, hm, hd⟩

/-- Distinct variables actually present after omission of zero calibration factors. -/
def properKeys (i : Fin 239) : Finset (SurfaceAncestorKey X) :=
  ((properTails i).bind Prod.snd).toFinset

/-- Each tail retains a genus-two pair on a proper effective subclass. -/
theorem properKeys_support (i : Fin 239) {q : SurfaceAncestorKey X} (hq : q ∈ properKeys i) :
    (∃ x y, q = pairKey q.beta x y) ∧ (∃ d : X.Curve, q.beta + d = curve i) ∧
      X.effective.energy q.beta < X.effective.energy (curve i) := by
  obtain ⟨t, ht, hq⟩ := Multiset.mem_bind.mp (Multiset.mem_toFinset.mp hq)
  have hs : ∃ (b : X.Curve) (x y : SurfaceInsertion X) (d : X.Curve),
      t.2 = {pairKey b x y} ∧ b + d = curve i ∧
      X.effective.energy b < X.effective.energy (curve i) := by
    unfold properTails at ht
    rcases Multiset.mem_add.mp ht with ht | ht
    · exact tailsAt_support mainTerm_support _ _ _ _ _ ht
    · exact tailsAt_support (second_support _) _ _ _ _ _ ht
  obtain ⟨b, x, y, d, hm, hd, he⟩ := hs
  change q ∈ t.2 at hq
  rw [hm, Multiset.mem_singleton] at hq
  subst q
  exact ⟨⟨x, y, rfl⟩, ⟨d, hd⟩, he⟩

/-- The complete list of ancestor roots to certify, before dependency closure. -/
def roots : Finset (SurfaceAncestorKey X) := leadingKeys ∪ Finset.univ.biUnion properKeys

/-- The numerical result is computed from checked ancestors and the ordered tail expression. -/
def result (v : SurfaceAncestorKey X → ℚ) (i : Fin 239) : ℚ :=
  v (leading i) + RationalTerms.eval v (properTails i)

/-- A local check on the original ancestor recurrence suffices, including its terminal rows. -/
theorem accepted (Q : Finset (SurfaceAncestorKey X)) (v : SurfaceAncestorKey X → ℚ)
    (hcheck : checkAncestorValues (SurfaceGenusTwoBlowupLowPsi.ancestorValue 0) Q v = true)
    (i : Fin 239) (hlead : leading i ∈ Q) (htails : properKeys i ⊆ Q) :
    CheckedDescendant 0 (requests i) (result v i) := by
  have hv := checkAncestorValues_sound _ _ _ hcheck
  let f := SurfaceGenusTwoBlowupDescendants.ancestorValue (X := X) 0
  have hm : queryValue? 0 (requests i) =
      some (RationalTerms.eval f (pairMixed (curve i) (first i) (second i))) :=
    queryValueWith?_pair (X := X) (SurfaceGenusTwoBlowupRecursion.values 0)
      (curve i) (first i) (second i)
  have ht : RationalTerms.eval f (properTails i) = RationalTerms.eval v (properTails i) := by
    apply RationalTerms.eval_congr
    intro t ht q hq
    exact (hv q (htails (Multiset.mem_toFinset.mpr
      (Multiset.mem_bind.mpr ⟨t, ht, hq⟩)))).symm
  have hl : f (leading i) = v (leading i) := (hv _ hlead).symm
  apply CheckedDescendant.mixed
  rw [hm, transfer, RationalTerms.eval_add, RationalTerms.eval_term,
    Multiset.map_singleton, Multiset.prod_singleton, map_one, one_mul, hl, ht, result]

/-- An ancestor table covering every root and its recursively checked dependencies
would complete the existing ordered benchmark. This is conditional on those checks. -/
theorem complete (Q : Finset (SurfaceAncestorKey X)) (v : SurfaceAncestorKey X → ℚ)
    (hcheck : checkAncestorValues (SurfaceGenusTwoBlowupLowPsi.ancestorValue 0) Q v = true)
    (hroots : roots ⊆ Q) {q : SurfaceQuery X} (h : q ∈ fewMarkingQueries X) :
    ∃ z, CheckedDescendant 0 q z := by
  by_cases hprev : q ∈ F1EnergyFourMarkedBenchmark.covered
  · exact (F1EnergyFourMarkedBenchmark.covered_checked hprev).2
  have hm := Finset.mem_sdiff.mpr ⟨h, hprev⟩
  rw [← coverage] at hm
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
  refine ⟨result v i, accepted Q v hcheck i (hroots (Finset.mem_union_left _
    (mem_leadingKeys i))) ?_⟩
  exact fun _ hq ↦ hroots (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq⟩))

end AxiomaticGW.GKM.F1Interior
