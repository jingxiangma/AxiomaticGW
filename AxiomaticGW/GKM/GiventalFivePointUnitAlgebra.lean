/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalFivePointTopFrameLabels

/-! # Cancellation at a unit on a five-pointed rational curve

At a fixed central colour, the inverse-leg coefficients are collected
with the one- and two-edge contributions. The remaining three terms
are the three partitions of the four old labels into pairs.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalFivePointUnitAlgebra

open GiventalFivePointTopFrame

variable {K : Type*} [CommRing K]

/-- Smooth terms. Here `b d i` is the inverse leg of order `d` at label `i`.
The two translations have row sums `t` and `z`. -/
def smooth (t z : K) (b : ℕ → Fin 5 → K) : K :=
  (z + 3 * t ^ 2) * (∏ i, b 0 i) +
  (∑ j, t * (∏ i, b ((Pi.single j 1 : Fin 5 → ℕ) i) i) * 3) +
  (∑ j, ∏ i, b ((Pi.single j 2 : Fin 5 → ℕ) i) i) +
  ∑ h : Pair, (∏ i, b ((Pi.single (labels h (.inr 0)) 1 : Fin 5 → ℕ) i +
    (Pi.single (labels h (.inr 1)) 1 : Fin 5 → ℕ) i) i) * 2

/-- A trivalent tail with pair weights `p` and `q` for the two flag orders. -/
def branch (t : K) (b : ℕ → Fin 5 → K) (p q : Fin 5 → Fin 5 → K) (h : Pair) : K :=
  let x := ![labels h (.inl 0), labels h (.inl 1), labels h (.inl 2)]
  let u := labels h (.inr 0)
  let v := labels h (.inr 1)
  (t * p u v + q u v) * (∏ i, b 0 (x i)) +
    p u v * ∑ j, ∏ i, b ((Pi.single j 1 : Fin 3 → ℕ) i) (x i)

/-- Two trivalent tails and their common central mark. -/
def fork (b : ℕ → Fin 5 → K) (p : Fin 5 → Fin 5 → K) (k : Fin 5) (j : Fin 3) : K :=
  let e := treeLabels k j
  b 0 (e (.inl 0)) * p (e (.inl 2)) (e (.inl 1)) * p (e (.inr 0)) (e (.inr 1))

/-- One contraction of the quadratic metric identity on two pairs of states. -/
def split (b : ℕ → Fin 5 → K) (p q : Fin 5 → Fin 5 → K) (i j k l : Fin 5) : K :=
  q i j * (b 0 k * b 0 l) + q k l * (b 0 i * b 0 j) + p i j * p k l

private theorem pairs (f : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → K) :
    (∑ h : Pair, f (labels h (.inl 0)) (labels h (.inl 1)) (labels h (.inl 2))
      (labels h (.inr 0)) (labels h (.inr 1))) =
      (f 1 3 4 0 2 + f 2 3 4 0 1) +
      (f 2 4 0 1 3 + f 3 4 0 1 2) +
      (f 3 0 1 2 4 + f 4 0 1 2 3) +
      (f 4 1 2 3 0 + f 0 1 2 3 4) +
      (f 0 2 3 4 1 + f 1 2 3 4 0) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_five]
  simp only [Fintype.sum_bool]
  rfl

private theorem trees (f : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → K) :
    (∑ k, ∑ j, f (treeLabels k j (.inl 0)) (treeLabels k j (.inl 2))
      (treeLabels k j (.inl 1)) (treeLabels k j (.inr 0)) (treeLabels k j (.inr 1))) =
      (f 0 4 3 1 2 + f 0 2 4 1 3 + f 0 2 3 1 4) +
      (f 1 0 4 2 3 + f 1 3 0 2 4 + f 1 3 4 2 0) +
      (f 2 1 0 3 4 + f 2 4 1 3 0 + f 2 4 0 3 1) +
      (f 3 2 1 4 0 + f 3 0 2 4 1 + f 3 0 1 4 2) +
      (f 4 3 2 0 1 + f 4 1 3 0 2 + f 4 1 2 0 3) := by
  rw [Fin.sum_univ_five]
  simp only [Fin.sum_univ_three]
  rfl

/-- After inserting the unit in slot zero, only the three metric contractions remain.
No division by a norm or a state is used. -/
theorem collect (t z : K) (b : ℕ → Fin 5 → K) (p q : Fin 5 → Fin 5 → K)
    (h₀ : b 0 0 = 1) (h₁ : b 1 0 = -t) (h₂ : b 2 0 = -z)
    (hp : ∀ i, p 0 i = -b 1 i) (hq : ∀ i, q 0 i = -b 2 i)
    (sp : ∀ i j, p i j = p j i) (sq : ∀ i j, q i j = q j i) :
    smooth t z b + (∑ h, branch t b p q h) + (∑ k, ∑ j, fork b p k j) =
    split b p q 1 2 3 4 + split b p q 1 3 2 4 + split b p q 1 4 2 3 := by
  have hp' (i) : p i 0 = -b 1 i := (sp i _).trans (hp i)
  have hq' (i) : q i 0 = -b 2 i := (sq i _).trans (hq i)
  unfold smooth branch fork split
  rw [pairs (fun _ _ _ u v ↦ (∏ i, b ((Pi.single u 1 : Fin 5 → ℕ) i +
    (Pi.single v 1 : Fin 5 → ℕ) i) i) * 2),
    pairs (fun i j k u v ↦
      (t * p u v + q u v) * (∏ r, b 0 (![i,j,k] r)) +
        p u v * ∑ m, ∏ r, b ((Pi.single m 1 : Fin 3 → ℕ) r) (![i,j,k] r)),
    trees (fun i j k u v ↦ b 0 i * p j k * p u v)]
  simp +decide only [Fin.sum_univ_five, Fin.prod_univ_five, Fin.sum_univ_three,
    Fin.prod_univ_three, Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Nat.reduceAdd,
    h₀, h₁, h₂, hp, hq, hp', hq', sp, sq]
  ring

end AxiomaticGW.GKM.GiventalFivePointUnitAlgebra
