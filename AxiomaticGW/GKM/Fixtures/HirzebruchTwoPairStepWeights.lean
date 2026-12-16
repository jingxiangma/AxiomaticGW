/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairRaised

/-! # The fixed-point weights after one original cotangent increment

For an increment at the first label the residual classes are the diagonal
with the second power, a forgotten flag, the two splits and the stable tail.
Interchanging the two labels gives the same identity with the splits exchanged.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients

variable {V : Type} [AddCommGroup V] [Module Coefficient V]
    (w t A A' B B' : Coefficient) (a b : ℕ) (D R S J T : V)

/-- Calibrated first increment. The new state is evaluated once at each
endpoint of the lower primitive graph. A complete tail leaves the diagonal. -/
def wallIncrement : V :=
  let u := raisedOne w t A A' a
  let v := raisedOne (-w) (t + w) A' A a
  (raisedTwo w t A A' a * B) • D +
    edgeScale w t • ((v*B'/(-w) * 0^b) • T + (v*B) • S +
      (u*B' * w^b) • J + (-w*u*B) • R)


end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked
