/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairEndPower
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairMiddlePower
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairStarPowerSeries

/-! # Original cotangent powers on all forty ordered exceptional supports

Use the signed moving character only at unstable marked tips. A marked
trivalent rational vertex has vanishing cotangent class. The middle of the
chain and the four-point vertex of the cycle retain their stable powers.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairStabilization (stable)
open EllipticPairVolumes (Geometry ellipticBoundary)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)

local notation "V" => C.H 1 (Fin 2)
local notation "D" => Fin 2 → ℕ

/-- Original powers in the same slot order as the primary archive.
In particular the moving tip of a chain contributes minus the wall weight. -/
def powerStable (w : Coefficientˣ) (t : Coefficient) (d : D) : Fin 20 → V :=
  let z := pole w 0
  let h := (w+t)/((w : Coefficient)*t)
  let far := -(w : Coefficient)
  ![bothPower U N P h z d, splitPower N P h z 1 z d, splitPower N P h z 0 z d,
    tailPower F N P h z 0 0 d,
    bothPower U N P h w d, splitPower N P h w 1 0 d, splitPower N P h w 1 far d,
    splitPower N P h w 0 0 d, middlePower U F N P h w d, tailPower F N P h w 0 far d,
    splitPower N P h w 0 far d, tailPower F N P h w far 0 d, tailPower F N P h w 0 0 d,
    starCenterPower U N P h w d, starRetainedPower U N P h w 1 d,
    starRetainedPower U N P h w 0 d, starTogetherPower U F N P h w d,
    starDistinctPower N P h w d, cyclePower N P w d, pointPower F N P d]

/-- Sum the marked placements at one orientation in fixed coordinates. -/
def powerWall (w : Coefficientˣ) (t : Coefficient) (p q : Fin 4)
    (A B : Fin 4 → Coefficient) (d : D) : V :=
  ∑ i, (moving w t i * A (images p q i).1 * B (images p q i).2) • powerStable U F N P w t d i

/-- Use each recorded leading coefficient and both independent linear
restrictions. The powers still refer to the original labelled markings. -/
def powerFromRows (lead : Bool → Fin 20 → Coefficient)
    (ins : Bool → Fin 20 → Fin 2 → Fin 4 → Coefficient) (a b : Fin 4 → Coefficient) (d : D) : V :=
  let part (r : Bool) := ∑ i, (lead r i * denominator (wallWeight r) i *
    (∑ j, ins r i 0 j * a j) * (∑ j, ins r i 1 j * b j)) •
      powerStable U F N P (wallWeight r) (transverse r) d i
  part false + part true

/-- The direct expansion at zero powers has exactly the primary stabilizations. -/
theorem powerStable_zero (w : Coefficientˣ) (t : Coefficient) :
    powerStable U F N P w t 0 = stabilized U F N P w t := by
  simp only [powerStable, bothPower_zero, splitPower_zero, tailPower_zero, middlePower_zero,
    starCenterPower_zero, starRetainedPower_zero, starTogetherPower_zero,
    starDistinctPower_zero, cyclePower_zero, pointPower_zero]
  rfl

theorem powerFromRows_zero (lead : Bool → Fin 20 → Coefficient)
    (ins : Bool → Fin 20 → Fin 2 → Fin 4 → Coefficient) (a b : Fin 4 → Coefficient) :
    powerFromRows U F N P lead ins a b 0 = fromRows U F N P lead ins a b := by
  simp only [powerFromRows, powerStable_zero, fromRows]


end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked
