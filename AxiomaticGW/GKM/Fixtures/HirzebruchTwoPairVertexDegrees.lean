/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairSmallDegrees

/-! # Elliptic vertex degrees with two ordered smoothing flags

The Hodge factor pulls back along the map forgetting an old mark of
cotangent power zero. The string equation then lowers either positive
flag power by one. Pascal's identity gives exactly the same recursion
for the archive multiplicities, down to the two-point integral.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairVolumes (ellipticBoundary)
open PsiBoundaryExpansion (string_integral)

private def countAt (m a b i : ℕ) :=
  if i ≤ a ∧ m - i ≤ b then m.choose i else 0

private theorem ways_sum (m a b : ℕ) :
    ways m [a, b] = ∑ i ∈ Finset.range (m + 1), countAt m a b i := by
  simp only [ways, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, countAt]

-- Count the sequences by which flag loses the first unit of power.
private theorem ways_succ (m a b : ℕ) :
    ways (m + 1) [a, b] =
      (if a = 0 then 0 else ways m [a-1, b]) + (if b = 0 then 0 else ways m [a, b-1]) := by
  let p (i : ℕ) := if a = 0 then 0 else countAt m (a-1) b i
  let q (i : ℕ) := if b = 0 then 0 else countAt m a (b-1) i
  have hz : countAt (m + 1) a b 0 = q 0 := by
    simp only [countAt, q, Nat.choose_zero_right]
    split_ifs <;> omega
  have last : q (m + 1) = 0 := by
    simp only [q, countAt, Nat.choose_succ_self, ite_self]
  have step (i : ℕ) : countAt (m + 1) a b (i + 1) = p i + q (i + 1) := by
    simp only [p, q, countAt, Nat.choose_succ_succ, Nat.succ_eq_add_one]
    by_cases hi : m < i + 1
    · rw [Nat.choose_eq_zero_of_lt hi]
      split_ifs <;> omega
    split_ifs <;> omega
  rw [ways_sum, Finset.sum_range_succ', hz]
  simp only [step, Finset.sum_add_distrib]
  rw [add_assoc, ← Finset.sum_range_succ' q]
  rw [Finset.sum_range_succ q, last, add_zero, ways_sum, ways_sum]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp only [p, q, ha, hb, if_true, if_false, Finset.sum_const_zero]

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    (L : EllipticPairVolumes.Geometry U F N P)
    {S : Type} [Fintype S] (s : StableArity 1 S) (i j : S) (hij : i ≠ j)

private def degree (N : NonseparatingPushforward C I) (P : PsiClasses C)
    (h a b : ℕ) : Coefficient :=
  I.integrate 1 _ s (ellipticBoundary N s ^ h * (P.psi 1 _ s i ^ a * P.psi 1 _ s j ^ b)) * 24

include L hij in
private theorem degree_string (h a b : ℕ) :
    degree s.option (some i) (some j) N P h a b =
    (if a = 0 then 0 else degree s i j N P h (a-1) b) +
      (if b = 0 then 0 else degree s i j N P h a (b-1)) := by
  classical
  let d : S → ℕ := Pi.single i a + Pi.single j b
  have di : d i = a := by
    simp only [d, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero]
  have dj : d j = b := by
    simp only [d, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, zero_add]
  have du : (fun t : Option S ↦ t.elim 0 d) = Pi.single (some i) a + Pi.single (some j) b := by
    funext x
    cases x with
    | none => simp only [Option.elim_none, Pi.add_apply,
        Pi.single_eq_of_ne (Ne.symm (Option.some_ne_none _)), zero_add]
    | some x => simp only [Option.elim_some, d, Pi.add_apply, Pi.single_apply,
        Option.some.injEq]
  have update (x y : S) (hne : x ≠ y) (u v : ℕ) :
      Function.update (Pi.single x u + Pi.single y v : S → ℕ) x (u-1) =
        Pi.single x (u-1) + Pi.single y v := by
    funext z
    by_cases hz : z = x
    · subst z
      rw [Function.update_self, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero]
    · simp only [Function.update_of_ne hz, Pi.add_apply, Pi.single_eq_of_ne hz]
  have ui : Function.update d i (a-1) = Pi.single i (a-1) + Pi.single j b := update i j hij a b
  have uj : Function.update d j (b-1) = Pi.single i a + Pi.single j (b-1) := by
    rw [show d = Pi.single j b + Pi.single i a from add_comm _ _, update j i hij.symm,
      add_comm]
  have hu := string_integral U F N P L.K L.hK L.T L.vol s (ellipticBoundary N s ^ h) d
  rw [map_pow, EllipticPairVolumes.forget F N L.G, du, P.monomial_add, P.monomial_single,
    P.monomial_single, ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset S)) ?_,
    Finset.sum_pair hij, di, dj, ui, uj] at hu
  · simp only [degree, hu, P.monomial_add, P.monomial_single, add_mul, ite_mul, zero_mul]
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rw [if_pos]
    simp only [d, Pi.add_apply, Pi.single_eq_of_ne hx.1, Pi.single_eq_of_ne hx.2, zero_add]

include L hij in
/-- The Hodge and flag monomial at any genus-one vertex with m old marks.
The degree includes the factor of 24 used by the archive numerator. -/
theorem double_degree (m : ℕ) (hc : Fintype.card S = m + 2)
    (h : ℕ) (hh : h ≤ 1) (a b : ℕ) :
    I.integrate 1 _ s (ellipticBoundary N s ^ h * (P.psi 1 _ s i ^ a * P.psi 1 _ s j ^ b)) *
      24 = if h + a + b = m + 2 then (ways m [a, b] : Coefficient) else 0 := by
  classical
  change degree s i j N P h a b = _
  induction m generalizing S a b with
  | zero => exact double_degree_small L s i j hij 0 (by decide) hc h hh a b
  | succ m ih =>
    have hcard : ({i, j} : Finset S).card < (Finset.univ : Finset S).card := by
      rw [Finset.card_pair hij, Finset.card_univ, hc]
      omega
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    let T := {x : S // x ≠ k}
    let e : Option T ≃ S := Equiv.optionSubtypeNe k
    let x : T := ⟨i, Ne.symm hk.1⟩
    let y : T := ⟨j, Ne.symm hk.2⟩
    have hxy : x ≠ y := fun h ↦ hij (congrArg Subtype.val h)
    have ht : Fintype.card T = m + 2 := by
      have hcard' := Fintype.card_congr e
      rw [Fintype.card_option, hc] at hcard'
      omega
    have t : StableArity 1 T := by unfold StableArity; omega
    have he : degree t.option (some x) (some y) N P h a b = degree s i j N P h a b := by
      rw [degree, degree, ← I.integrate_rename 1 _ _ t.option s e]
      simp only [map_mul, map_pow, EllipticPairVolumes.rename, P.rename_psi]
      rfl
    rw [← he, degree_string L t x y hxy, ih t x y hxy ht, ih t x y hxy ht, ways_succ,
      Nat.cast_add]
    split_ifs <;> first | omega | simp only [Nat.cast_zero, zero_add, add_zero]

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked
