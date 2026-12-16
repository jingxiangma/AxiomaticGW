/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedBoundaryHigher
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedLoopCubic
import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTreeWeights

/-! # The two nonseparating slots at cubic order

The normalized numerator on the elliptic component is linear in the Hodge
line. For the first slot one needs the quadratic part of the two poles and
the product of each linear pole with this line. The trivalent center of the
second slot leaves only a divisor before the two gluings.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedLoopCubicWeights

open EquivariantCoefficients (Coefficient)
open HirzebruchTwoWindow (wallWeight transverse)
open HirzebruchTwoMarkedDoubleCover (near)
open HirzebruchTwoMarkedBoundaryHigher (layers times flag hodge)
open HirzebruchTwoMarkedLoopCubic (branch square mixed center_psi center_hodge branch_hodge)
open HirzebruchTwoMarkedTreeWeights (diagonal_near)
open LoopSeparatingGysin (loopStable markedStable loopPush)
open GenusTwoClassicalCubicRows (columns)
open StrataModule (basis)

local notation "X" => SurfaceTarget.hirzebruchOne

/-- Coefficients of the two slots in the original cubic graph frame.
The factor of two counts the two ordered flags of the closing edge. -/
def coeff (r : Bool) : Fin 2 → Fin 49 → Coefficient :=
  let w := (wallWeight r : Coefficient)
  let v := w⁻¹
  let b := -(transverse (!r) / (w * transverse r)) / 12
  let c := 2 * b * v
  let e (j : Fin 49) (a : Coefficient) : Fin 49 → Coefficient := Pi.single j a
  ![e 26 (2 * v ^ 2 - c) + e 27 (v ^ 2 - c) +
    e 24 c + e 28 (-c) + e 44 (c / 2) + e 31 c + e 37 c,
    e 31 (2 * (v - b)) + e 30 b + e 46 (b / 2) + e 41 b]

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {S : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    {A : ∀ g T, [Fintype T] → StrataRealization C g T}
    (L : GiventalKappaRealization.Laws A U S N P)
    (G : EllipticPairVolumes.Geometry U S N P)

theorem single_sum (Z : StrataRealization C 2 (Fin 1)) (d : Fin 49) (c : Coefficient) :
    ∑ j, (Pi.single d c : Fin 49 → Coefficient) j • Z.map (basis (columns j)) =
      c • Z.map (basis (columns d)) := by
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ _), Pi.single_eq_same]
  intro j _ hj
  rw [Pi.single_eq_of_ne hj, zero_smul]

private theorem hodge_one {T : Type} [Fintype T] (r : Bool) (s : StableArity 1 T) :
    hodge N (near r) s 1 = EllipticClassicalDiagonal.diagonal X (near r) •
      (12 : Coefficient) • EllipticPairVolumes.ellipticBoundary N s := by
  simp only [hodge, ↓reduceIte, zero_ne_one, zero_sub, EllipticClassicalDiagonal.diagonal,
    smul_smul]
  rw [div_mul_cancel₀ _ (by norm_num), neg_smul]

local notation "Z" => A 2 (Fin 1)

include L G in
/-- The cubic part of either nonseparating support before multiplying
by the graph constant and insertion. -/
theorem cubic (r : Bool) (i : Fin 2) :
    layers P U S N r 2 (i.natAdd 6) =
      ∑ j, coeff r i j • (Z).map (basis (columns j)) := by
  letI : Algebra ℕ Coefficient := Semiring.toNatAlgebra
  letI : Algebra ℤ Coefficient := Ring.toIntAlgebra _
  let p := near r
  let w := wallWeight r
  have h₀ := square L false
  have h₁ := square L true
  have g₀ := branch_hodge L G false
  have g₁ := branch_hodge L G true
  simp only [branch, Bool.false_eq_true, ↓reduceIte] at h₀ h₁ g₀ g₁
  fin_cases i
  · change loopPush N (times (times (hodge N p loopStable) (flag P loopStable none w))
      (flag P loopStable (some none) w) 2) = ∑ j, coeff r 0 j • (Z).map (basis (columns j))
    simp only [times, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, flag, zero_add, Nat.reduceAdd, pow_zero, pow_one, one_smul,
      p, w, hodge_one, diagonal_near, coeff, Matrix.cons_val_zero, Pi.add_apply, add_smul,
      Finset.sum_add_distrib, single_sum]
    simp only [hodge, Nat.reduceEqDiff, ↓reduceIte, smul_zero, sub_zero, one_mul, mul_one,
      add_mul, smul_mul_assoc, mul_smul_comm, map_add, map_smul, map_zero,
      mixed L, h₀, h₁, g₀, g₁]
    module
  · change loopPush N (PsiBoundaryExpansion.tailPush S markedStable (some 0)
      (times (times (hodge N p markedStable) (flag P markedStable none w))
        (flag P markedStable (some 0) w) 1)) = ∑ j, coeff r 1 j • (Z).map (basis (columns j))
    simp only [times, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, flag, zero_add, pow_zero, pow_one, one_smul, p, w, hodge_one,
      diagonal_near, coeff, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply, add_smul,
      Finset.sum_add_distrib, single_sum]
    simp only [hodge, Nat.reduceEqDiff, ↓reduceIte, smul_zero, sub_zero, one_mul, mul_one,
      map_add, map_smul, center_psi L, center_hodge L G]
    module

end AxiomaticGW.GKM.HirzebruchTwoMarkedLoopCubicWeights
