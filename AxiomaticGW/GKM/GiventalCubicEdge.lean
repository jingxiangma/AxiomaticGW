/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNovikovGraphAction
import AxiomaticGW.GKM.GiventalGraphNode
import AxiomaticGW.GKM.GiventalThreePoint

/-! # The cubic two-flag coefficient of the Novikov graph action

The quotient by the sum of the two flags gives the mixed entry from the
ordered pair of legs of degrees two and one and the degree-three axis term.
These identities concern the signed leg formulas. Their interpretation as
inverse-loop coefficients requires the indicated orders in the certified jet.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalCubicEdge

open GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
open GiventalGraphNode (leg_projector)

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    [Algebra ℚ K] {g h : ι → NovikovSeries D K}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (c : Certified D E n g h R T)

local notation "π" => project D E
local notation "J" => factors c

/-- In positive bidegree only the negative transported inverse metric remains. -/
private theorem numerator (p q : ℕ) (hpq : p + q ≠ 0) (i j : ι) :
    GiventalMetricEdge.numerator (fun k ↦ π (g k)) (fun k ↦ π (h k))
      (fun m ↦ (R m).map π) p q i j =
        -(∑ k, (J).leg p i (Pi.single k 1) * π (h k) * (J).leg q j (Pi.single k 1)) := by
  simp only [GiventalMetricEdge.numerator, hpq, false_and, if_false, zero_sub,
    Matrix.map_apply, leg_projector, inverseLeg, pow_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc _ (π (g k)) (π (h k)), mul_comm (π (g k)) (π (h k)),
    (laws c).reciprocal, mul_one]
  ring

/-- An undecorated second flag selects one column of the inverse leg. -/
theorem axis (p : ℕ) (i j : ι) :
    (J).edge p 0 i j = -(J).leg (p+1) i (Pi.single j 1) * π (h j) := by
  change GiventalMetricEdge.edge _ _ _ p 0 i j = _
  rw [GiventalMetricEdge.axis_right, numerator c _ _ (Nat.succ_ne_zero p)]
  simp only [leg_zero, Pi.single_apply, apply_ite, map_one, map_zero, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact (neg_mul ((J).leg (p+1) i (Pi.single j 1)) (π (h j))).symm

/-- The two nonzero flag powers determine a mixed contraction. Subtracting
the other axis gives the positive third-leg term at the second color. -/
theorem mixed (i j : ι) :
    (J).edge 1 1 i j = -(∑ k, (J).leg 2 i (Pi.single k 1) * π (h k) *
      (J).leg 1 j (Pi.single k 1)) + (J).leg 3 i (Pi.single j 1) * π (h j) := by
  have he : (J).edge 1 1 i j + (J).edge 2 0 i j =
      GiventalMetricEdge.numerator (fun k ↦ π (g k)) (fun k ↦ π (h k))
        (fun m ↦ (R m).map π) 2 1 i j := GiventalMetricEdge.interior 1 0 i j
  rw [axis, numerator c 2 1 (by decide)] at he
  linear_combination he

end AxiomaticGW.GKM.GiventalCubicEdge
