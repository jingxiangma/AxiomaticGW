/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedBoundaryHigher
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedLoopQuadratic
import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTreeQuadraticFrame
import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTreeWeights

/-! # The two nonseparating slots in codimension two at 2E

Slot 13 retains the linear elliptic contribution and a pole at either
branch. In slot 14 the rational center already supplies the second node,
so only the fundamental term of the elliptic factor survives.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedLoopQuadraticWeights

open EquivariantCoefficients (Coefficient)
open HirzebruchTwoWindow (wallWeight transverse)
open HirzebruchTwoMarkedDoubleCover (near)
open HirzebruchTwoMarkedBoundaryHigher (layers times flag hodge)
open HirzebruchTwoMarkedNodeQuadratic (loop_first loop_second loop_tail)
open HirzebruchTwoMarkedTreeQuadratic (single_sum)
open HirzebruchTwoMarkedTreeWeights (diagonal_near)
open LoopSeparatingGysin (loopStable markedStable loopPush)
open HodgeBoundarySquareRows (columns)
open StrataModule (basis)

local notation "X" => SurfaceTarget.hirzebruchOne

/-- The coefficients in slots 13 and 14 before the moving amplitude and insertion. -/
def coeff (r : Bool) : Fin 2 → Fin 17 → Coefficient :=
  let w := (wallWeight r : Coefficient)
  let b := -(transverse (!r) / (w * transverse r)) / 12
  ![Pi.single 10 b + Pi.single 11 (2 * (w⁻¹ - b)) + Pi.single 12 (-b) +
    Pi.single 13 (2 * b) + Pi.single 14 b + Pi.single 15 b + Pi.single 16 (b / 2),
    Pi.single 13 1]

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {S : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    {A : ∀ g T, [Fintype T] → StrataRealization C g T}
    (L : GiventalKappaRealization.Laws A U S N P)
    (G : EllipticPairVolumes.Geometry U S N P)

local notation "Z" => A 2 (Fin 1)
local notation "col" => fun j ↦ StrataRealization.map Z (basis (columns j))

include L G in
private theorem smooth (r : Bool) :
    layers P U S N r 1 6 =
      (wallWeight r : Coefficient)⁻¹ • col 11 + (wallWeight r : Coefficient)⁻¹ • col 11 +
      EllipticClassicalDiagonal.diagonal X (near r) •
        (col 10 - (2 : Coefficient) • col 11 - col 12 + (2 : Coefficient) • col 13 +
          col 14 + col 15 + (1/2 : Coefficient) • col 16) := by
  let p := near r
  let w := wallWeight r
  change loopPush N (times (times (hodge N p loopStable) (flag P loopStable none w))
    (flag P loopStable (some none) w) 1) = _
  simp only [times, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, hodge, flag, Nat.reduceEqDiff, ↓reduceIte, zero_add, pow_zero, pow_one,
    smul_zero,
    sub_zero, zero_sub, one_smul, one_mul, mul_one, map_add, map_neg, map_smul, loop_first L,
    loop_second L, HirzebruchTwoMarkedLoopQuadratic.hodge L G]
  rw [← neg_smul, smul_smul, ← div_eq_mul_one_div, EllipticClassicalDiagonal.diagonal]
  exact (add_assoc _ _ _).symm

include L G in
/-- The degree-two class in either nonseparating slot, in the seventeen-column frame. -/
theorem quadratic (r : Bool) (i : Fin 2) :
    layers P U S N r 1 (i.natAdd 6) =
      ∑ j, coeff r i j • (Z).map (basis (columns j)) := by
  fin_cases i
  · change layers P U S N r 1 6 = ∑ j, coeff r 0 j • (Z).map (basis (columns j))
    rw [smooth L G, diagonal_near]
    simp only [coeff, Matrix.cons_val_zero, Pi.add_apply, add_smul,
      Finset.sum_add_distrib, single_sum]
    simp only [smul_sub, smul_add, two_mul, add_smul, neg_smul, sub_smul, two_smul]
    simp only [smul_smul, ← mul_div_assoc, mul_one]
    abel
  · change loopPush N (PsiBoundaryExpansion.tailPush S markedStable (some 0)
      (times (times (hodge N (near r) markedStable) (flag P markedStable none (wallWeight r)))
        (flag P markedStable (some 0) (wallWeight r)) 0)) =
      ∑ j, (Pi.single 13 (1 : Coefficient) : Fin 17 → Coefficient) j • (Z).map (basis (columns j))
    simp only [times, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hodge, flag,
      Nat.reduceEqDiff, ↓reduceIte, pow_zero, smul_zero, sub_zero, one_smul, one_mul,
      loop_tail L, single_sum]

end AxiomaticGW.GKM.HirzebruchTwoMarkedLoopQuadraticWeights
