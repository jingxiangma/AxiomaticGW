/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedRay
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedJetCubic

/-! # Exceptional support of the cubic Novikov factors

Along the ray through 2E only the two colors on the exceptional wall
can vary. A crossing edge vanishes even at the origin. For an insertion
whose restriction to the wall vanishes the signed adjoint leg vanishes
there too. These assertions concern products before coefficient extraction.
-/

public section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedSupportFactors

open HirzebruchTwoMarkedRay
open HirzebruchTwoMarkedJetCubic (reciprocal shift vertex leg)
open GiventalMetricEdge (edge numerator)

variable {P : Mat} {g h : Fin 4 → Series} {R : ℕ → Mat} {T : ℕ → Fin 4 → Series}
    (H : Supported P g h R T)

include H

/-- All seven translated κ profiles are constant away from the exceptional
wall. Other profiles have zero weight in this jet. -/
theorem vertex_constant (i : Fin 4) (hi : ¬ Wall i) (genus m n p : ℕ) :
    Constant (vertex g h T i genus m n p) := by
  have a := H.translation 2 (by decide) i hi
  have b := H.translation 3 (by decide) i hi
  have c := H.translation 4 (by decide) i hi
  have two : Constant (2 : Series) := by simpa only [Nat.cast_ofNat] using constant_nat 2
  have three : Constant (3 : Series) := by simpa only [Nat.cast_ofNat] using constant_nat 3
  have sq := (a.pow 2).mul (show Constant (reciprocal 2) from constant_C _)
  have cube := (a.pow 3).mul (show Constant (reciprocal 6) from constant_C _)
  unfold vertex
  refine ((H.metric i hi).mul ((H.inverse i hi).pow genus)).mul ?_
  unfold shift
  split
  · exact constant_one
  · exact a
  · exact sq
  · exact b.add sq
  · exact cube
  · exact (a.mul b).add (three.mul cube)
  · exact (c.add (a.mul b)).add (two.mul cube)
  · exact constant_zero

/-- Off the wall, the signed adjoint only sees the stationary block of
the moving change of basis. -/
theorem leg_constant (i : Fin 4) (hi : ¬ Wall i) (t : Fin 4) (p : ℕ) (hp : p ≤ 3) :
    Constant (leg g h R (fun j ↦ P j t) p i) := by
  apply constant_sum
  intro j _
  by_cases hj : Wall j
  · have z := H.cross p hp j i (fun e ↦ hi (e.mp hj))
    exact ((((z.mul_left _).mul_left _).mul_right _).mul_right _).constant
  · have f := (constant_one.neg.pow p).mul (H.loop p hp j i hj hi)
    exact (((H.inverse i hi).mul f).mul (H.metric j hj)).mul (H.basis j hj t)

/-- A wall color sees no contribution from a basis class that restricts
to zero there, even after applying the moving leg. -/
theorem leg_vanish (i : Fin 4) (hi : Wall i) (t : Fin 4) (ht : Wall t)
    (p : ℕ) (hp : p ≤ 3) : Vanish (leg g h R (fun j ↦ P j t) p i) := by
  apply vanish_sum
  intro j _
  by_cases hj : Wall j
  · exact (H.restrict j hj t ht).mul_left _
  · have z := H.cross p hp j i (fun e ↦ hj (e.mpr hi))
    exact (((z.mul_left _).mul_left _).mul_right _).mul_right _

private theorem numerator_constant (i j : Fin 4) (hi : ¬ Wall i) (hj : ¬ Wall j)
    (p q : ℕ) (hpq : p + q ≤ 3) :
    Constant (numerator g h R p q i j) := by
  unfold numerator
  refine Constant.sub ?_ (((constant_one.neg.pow _).mul
    ((H.inverse i hi).mul (H.inverse j hj))).mul ?_)
  · split
    · exact H.inverse i hi
    · exact constant_zero
  apply constant_sum
  intro k _
  by_cases hk : Wall k
  · have z := H.cross p (by omega) k i (fun e ↦ hi (e.mp hk))
    exact ((z.mul_right _).mul_right _).constant
  · exact ((H.loop p (by omega) k i hk hi).mul (H.metric k hk)).mul
      (H.loop q (by omega) k j hk hj)

private theorem numerator_vanish (i j : Fin 4) (hij : ¬ (Wall i ↔ Wall j))
    (p q : ℕ) (hpq : p + q ≤ 3) : Vanish (numerator g h R p q i j) := by
  have ne : i ≠ j := by rintro rfl; exact hij Iff.rfl
  rw [numerator, if_neg (fun e ↦ ne e.2), zero_sub]
  apply Vanish.neg
  apply Vanish.mul_left
  apply vanish_sum
  intro k _
  by_cases hk : Wall k ↔ Wall i
  · exact (H.cross q (by omega) k j (fun e ↦ hij (hk.symm.trans e))).mul_left _
  · exact ((H.cross p (by omega) k i hk).mul_right _).mul_right _

/-- Division by the sum of the two flag variables preserves the stationary
block through total flag degree two. -/
theorem edge_constant (i j : Fin 4) (hi : ¬ Wall i) (hj : ¬ Wall j)
    (p q : ℕ) (hpq : p + q ≤ 2) : Constant (edge g h R p q i j) := by
  apply constant_sum
  intro a ha
  have := Finset.mem_range.mp ha
  exact (constant_one.neg.pow a).mul
    (numerator_constant H i j hi hj (p + 1 + a) (q - a) (by omega))

/-- The two loop factors meeting at the summation color cannot both stay
within a block when the edge crosses the exceptional wall. -/
theorem edge_vanish (i j : Fin 4) (hij : ¬ (Wall i ↔ Wall j))
    (p q : ℕ) (hpq : p + q ≤ 2) : Vanish (edge g h R p q i j) := by
  apply vanish_sum
  intro a ha
  have := Finset.mem_range.mp ha
  exact (numerator_vanish H i j hij (p + 1 + a) (q - a) (by omega)).mul_left _

end AxiomaticGW.GKM.HirzebruchTwoMarkedSupportFactors
