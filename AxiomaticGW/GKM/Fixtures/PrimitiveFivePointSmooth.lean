/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticContractionFactors
public import AxiomaticGW.GKM.GiventalFivePointUnitAlgebra

/-! # Smooth five-point terms for a certified quadratic jet

The mass of κ₁² on the rational five-pointed curve is five. Together
with the collision in κ₂, the two translations contribute three squares
of the linear row sum. The legs are evaluated before curve extraction.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM

open EquivariantCoefficients GiventalNovikovEdge Matrix TautologicalStratum
open GiventalNovikovGraphAction (factors)
open GiventalFivePointTopFrame
open GiventalUnitBoundary (corolla_coefficient)
open GiventalGraphAction (kappaDegree)
open BlowupQuantumIdempotents (Index)

namespace SurfaceQuadratic

open QuadraticContraction

variable (X : SurfaceTarget) {E : ℕ}
    {g h : Index X → NovikovSeries X.effective Coefficient}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (jet : GiventalNovikovJet.Certified X.effective E 2 g h R T)

/-- Symmetry factors take values in the same finite-energy quotient. -/
local instance fivePointSmoothRat : Algebra ℚ (Coefficients X.effective Coefficient E) :=
  rationalAlgebra X.effective Coefficient E

local notation "π" => project X.effective E
local notation "J" => factors jet
local notation "L" => projectedLoop X E R
local notation "C" => projectedCorrection X E R

private theorem vertex_five (i : Index X) :
    (J).vertex i 0 (Finsupp.single 2 1) + 5 * (J).vertex i 0 (Finsupp.single 1 2) =
      π (g i) * ((∑ j, C i j) + 3 * (∑ j, L i j) ^ 2) := by
  simp only [factors, pow_zero, mul_one]
  rw [mul_left_comm (5 : Coefficients X.effective Coefficient E), ← mul_add,
    PrimitiveNovikovWindow.QuadraticContraction.translated_pair
      (5 : Coefficients X.effective Coefficient E) 3 (by ring)]
  rw [translation_three X jet, GiventalUnitBoundary.translation_two jet (by decide)]
  rfl

/-- The weighted smooth strata account for exactly the translated corollas
in the order-two unit computation, with arbitrary moving input states. -/
theorem fivePoint_smooth (a : Fin 5 → Index X → NovikovSeries X.effective Coefficient) :
    (J).stratumCoefficient (kappaGenerator 0 _ stable 2) a +
      (J).stratumCoefficient (oneVertex 0 _ stable (Finsupp.single 1 2) 0) a * 5 +
      (∑ i, (J).stratumCoefficient (kappaPsi i) a * 3) +
      (∑ i, (J).stratumCoefficient (psiSq i) a) +
      (∑ p, (J).stratumCoefficient (doublePsi p) a * 2) =
    ∑ i, π (g i) *
      GiventalFivePointUnitAlgebra.smooth (∑ j, L i j) (∑ j, C i j)
        (fun d k ↦ (J).leg d i (a k)) := by
  have hk := corolla_coefficient J 0 stable (Finsupp.single 2 1) (fun _ ↦ 0)
    (by norm_num [kappaDegree, Finsupp.sum_single_index]) a
  have hs := corolla_coefficient J 0 stable (Finsupp.single 1 2) 0
    (by norm_num [kappaDegree, Finsupp.sum_single_index]) a
  have hm (i : Fin 5) := corolla_coefficient J 0 stable (Finsupp.single 1 1) (Pi.single i 1)
    (by simp only [kappaDegree, Finsupp.sum_single_index, mul_zero, PNat.one_coe, mul_one,
      Finset.sum_pi_single', Finset.mem_univ, if_true, Nat.le_refl]) a
  have hp (i : Fin 5) := corolla_coefficient J 0 stable 0 (Pi.single i 2)
    (by simp only [kappaDegree, Finsupp.sum_zero_index, zero_add, Finset.sum_pi_single',
      Finset.mem_univ, if_true, Nat.le_refl]) a
  have hd (p : Pair) := corolla_coefficient J 0 stable 0
    (Pi.single (labels p (.inr 0)) 1 + Pi.single (labels p (.inr 1)) 1)
    (by simp only [kappaDegree, Finsupp.sum_zero_index, zero_add, Pi.add_apply,
      Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true, Nat.le_refl]) a
  simp only [kappaGenerator, kappaPsi, psiSq, doublePsi, hk, hs, hm, hp, hd, Finset.sum_mul]
  have swap {S : Type} [Fintype S] (f : S → Index X → Coefficients X.effective Coefficient E) :
      (∑ j, ∑ i, f j i) = ∑ i, ∑ j, f j i := Finset.sum_comm
  rw [swap, swap, swap]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [GiventalFivePointUnitAlgebra.smooth, vertex_kappa, vertex_empty, pow_zero,
    mul_one, Pi.zero_apply, Pi.add_apply]
  rw [mul_right_comm _ _ (5 : Coefficients X.effective Coefficient E),
    mul_comm _ (5 : Coefficients X.effective Coefficient E), ← add_mul, vertex_five]
  conv_rhs => simp only [mul_add, Finset.mul_sum]
  simp only [mul_assoc]

end SurfaceQuadratic

namespace PrimitiveNovikovWindow

/-! ## Specialization to the first positive window -/

variable (X : SurfaceTarget)

/-- Symmetry factors take values in the same finite-energy quotient. -/
local instance primitiveFivePointSmoothRat : Algebra ℚ (Window X Coefficient) :=
  rationalAlgebra X.effective Coefficient (bound X)

local notation "π" => project X.effective (bound X)
local notation "J" => factors (certified_two X)
local notation "L" => projectedLoop X
local notation "C" => projectedCorrection X

/-- The weighted smooth strata account for exactly the translated corollas
in the order-two unit computation, with arbitrary moving input states. -/
theorem fivePoint_smooth (a : Fin 5 → Index X → NovikovSeries X.effective Coefficient) :
    (J).stratumCoefficient (kappaGenerator 0 _ stable 2) a +
      (J).stratumCoefficient (oneVertex 0 _ stable (Finsupp.single 1 2) 0) a * 5 +
      (∑ i, (J).stratumCoefficient (kappaPsi i) a * 3) +
      (∑ i, (J).stratumCoefficient (psiSq i) a) +
      (∑ p, (J).stratumCoefficient (doublePsi p) a * 2) =
    ∑ i, π (seriesNorm X i) *
      GiventalFivePointUnitAlgebra.smooth (∑ j, L i j) (∑ j, C i j)
        (fun d k ↦ (J).leg d i (a k)) :=
  SurfaceQuadratic.fivePoint_smooth X (certified_two X) a

end PrimitiveNovikovWindow
end AxiomaticGW.GKM
