/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNodeFactorization

/-! # The two first derivatives of the moving edge

In total bidegree two the mixed numerator is the negative contraction
of two leading edges against the moving diagonal metric. This identity
is in the Novikov quotient before selecting any curve coefficient.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoTrace

open GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
open GiventalNodeFactorization (edge_eq_bivector bivector)

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    [Algebra ℚ K] {g h : ι → NovikovSeries D K}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (c : Certified D E n g h R T) (hn : 2 ≤ n)

include hn in
/-- Exchanging the two colors moves the first cotangent to the opposite branch. -/
theorem edge_one_add (i j : ι) :
    (factors c).edge 1 0 i j + (factors c).edge 1 0 j i =
      -(∑ t, project D E (g t) * (factors c).edge 0 0 i t * (factors c).edge 0 0 j t) := by
  rw [add_comm, (factors c).swap 1 0 hn j i]
  change GiventalMetricEdge.edge _ _ _ 0 1 i j + GiventalMetricEdge.edge _ _ _ 1 0 i j = _
  rw [GiventalMetricEdge.interior 0 0]
  simp only [GiventalMetricEdge.numerator, Nat.zero_add, Nat.reduceAdd, Nat.reduceEqDiff,
    false_and, if_false, zero_sub, Matrix.map_apply, edge_eq_bivector, bivector, map_mul,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  ring

end AxiomaticGW.GKM.GiventalGenusTwoTrace
