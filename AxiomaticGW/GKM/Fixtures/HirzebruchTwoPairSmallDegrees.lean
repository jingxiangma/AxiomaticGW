/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairNumbers
public import AxiomaticGW.GKM.EllipticPairVolumes
import AxiomaticGW.Tautological.LegPsiRealization

/-! # Elliptic vertex degrees with up to three special points

The archived smoothing terms use units of 1/24. With a single flag
the top term has multiplicity one. With two distinct flags and one old
mark, the string equation gives one contribution for each positive power.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairVolumes (ellipticBoundary Geometry integral moment)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    (L : Geometry U F N P) {S : Type} [Fintype S]

include L in
/-- The one-flag normalization for an elliptic end with at most two old marks. -/
theorem single_degree (s : StableArity 1 S) (i : S)
    (m : ℕ) (hm : m ≤ 2) (hc : Fintype.card S = m + 1)
    (h : ℕ) (hh : h ≤ 1) (a : ℕ) :
    I.integrate 1 _ s (ellipticBoundary N s ^ h * P.psi 1 _ s i ^ a) * 24 =
      if h + a = m + 1 then 1 else 0 := by
  classical
  rw [mul_comm (ellipticBoundary N s ^ h), ← P.monomial_single,
    integral U F N P L s _ h (by omega), div_mul_cancel₀ _ (by norm_num)]
  simp only [moment, Finset.sum_pi_single', Finset.mem_univ, if_true, hh, true_and,
    hc, Nat.add_comm a h]
  by_cases ht : h + a = m + 1
  · have hn : ¬(m + 1 = 3 ∧ ∀ k, (Pi.single i a : S → ℕ) k + h < 3) := by
      rintro ⟨he, hlt⟩
      specialize hlt i
      rw [Pi.single_eq_same] at hlt
      omega
    rw [if_pos ht, if_pos ht, if_neg hn, Nat.cast_one]
  rw [if_neg ht, if_neg ht, Nat.cast_zero]

private theorem count_two (m h a b : ℕ) (hm : m ≤ 1) (hh : h ≤ 1)
    (ht : h + a + b = m + 2) :
    (if m + 2 = 3 ∧ a + h < 3 ∧ b + h < 3 then 2 else 1) = ways m [a, b] := by
  rcases show m = 0 ∨ m = 1 by omega with rfl | rfl
  · simp only [ways, show List.range (0 + 1) = [0] by decide, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.choose_zero_right, zero_add, add_zero]
    split_ifs <;> omega
  · simp only [ways, show List.range (1 + 1) = [0, 1] by decide, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.choose_zero_right, Nat.choose_self, add_zero,
      show 1 + 2 = 3 by decide, true_and]
    split_ifs <;> omega

include L in
/-- Ordered powers at distinct flags, with at most one unweighted old mark. -/
theorem double_degree_small (s : StableArity 1 S) (i j : S) (hij : i ≠ j)
    (m : ℕ) (hm : m ≤ 1) (hc : Fintype.card S = m + 2)
    (h : ℕ) (hh : h ≤ 1) (a b : ℕ) :
    I.integrate 1 _ s (ellipticBoundary N s ^ h * (P.psi 1 _ s i ^ a * P.psi 1 _ s j ^ b)) *
      24 = if h + a + b = m + 2 then (ways m [a, b] : Coefficient) else 0 := by
  classical
  have bound : (∀ k, (Pi.single i a : S → ℕ) k + (Pi.single j b : S → ℕ) k + h < 3) ↔
      a + h < 3 ∧ b + h < 3 := by
    constructor
    · intro hall
      simpa only [Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm,
        zero_add, add_zero] using And.intro (hall i) (hall j)
    · rintro ⟨ha, hb⟩ k
      by_cases hi : k = i
      · subst k
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero]
        exact ha
      rw [Pi.single_eq_of_ne hi, zero_add]
      by_cases hj : k = j
      · subst k
        rw [Pi.single_eq_same]
        exact hb
      rw [Pi.single_eq_of_ne hj]
      omega
  rw [mul_comm (ellipticBoundary N s ^ h), ← P.monomial_single, ← P.monomial_single,
    ← P.monomial_add, integral U F N P L s _ h (by omega), div_mul_cancel₀ _ (by norm_num)]
  simp only [moment, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
    Finset.mem_univ, if_true, hh, true_and, hc, bound, show a + b + h = h + a + b by omega]
  split
  · rename_i ht
    rw [count_two m h a b hm hh ht]
  · exact Nat.cast_zero

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked
