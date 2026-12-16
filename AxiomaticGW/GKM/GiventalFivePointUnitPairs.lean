/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalFivePointUnitAlgebra

/-! # The weight of a trivalent tail on an edge

The vertex norm cancels the inverse norm at the tail flag. The resulting
weight is the matrix action on a product of two undecorated legs.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalFivePointUnitAlgebra

variable {K ι : Type*} [CommRing K] [Fintype ι]

/-- Attach the two old states at one trivalent vertex using the given matrix. -/
def paired (M : Matrix ι ι K) (b : ι → ℕ → Fin 5 → K) (i : ι) (k l : Fin 5) : K :=
  ∑ j, M i j * (b j 0 k * b j 0 l)

/-- Exchanging the two old legs on the same tail preserves its weight. -/
theorem paired_comm (M : Matrix ι ι K) (b : ι → ℕ → Fin 5 → K) (i : ι) (k l : Fin 5) :
    paired M b i k l = paired M b i l k := by
  unfold paired
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (M i j * ·) (mul_comm _ _)

end AxiomaticGW.GKM.GiventalFivePointUnitAlgebra
