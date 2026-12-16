/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGenusTwoContraction
public import AxiomaticGW.GKM.GiventalGenusTwoRelations
public import AxiomaticGW.GKM.GiventalGenusTwoTraceEdge
public import AxiomaticGW.GKM.GiventalBoundaryPrecision
public import AxiomaticGW.GKM.Fixtures.EllipticPairTopContraction
import AxiomaticGW.GKM.GiventalUnitBoundary

/-! # Ordered genus-two handle at the top degree of its normalization

The eight unmarked columns are tested on the handle in units of 1/24.
Their sum is the contraction of the nineteen elliptic columns with the
moving inverse metric. All products are in the finite-energy quotient.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoTrace

open GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
open GiventalGenusTwoContraction (oneVertex twoVertices)
open EllipticPairTopContraction (smooth loop bridge nodes)
open GiventalGenusTwoBoundary (handleMass)

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    [Algebra ℚ K] {g h : ι → NovikovSeries D K}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (c : Certified D E n g h R T) (hn : 2 ≤ n)

attribute [local instance] GiventalNovikovEdge.rationalAlgebra

local notation "J" => GiventalGraphAction.Factors.truncate (factors c) hn
local notation "π" => project D E
local notation "κ" => (Finsupp.single (1 : ℕ+) (1 : ℕ))
local notation "e" t:arg => (fun _ : Fin 2 ↦ Pi.single t (1 : NovikovSeries D K))

private theorem vertex_one (i : ι) : (J).vertex i 1 0 = 1 := by
  simp only [GiventalGraphAction.Factors.truncate, factors, GiventalGraphAction.translation_zero,
    pow_one, mul_one]
  exact (mul_comm ..).trans ((laws c).reciprocal i)

private theorem vertex_zero (i : ι) : (J).vertex i 0 0 = π (g i) := by
  simp only [GiventalGraphAction.Factors.truncate, factors, GiventalGraphAction.translation_zero,
    pow_zero, mul_one]

private theorem vertex_raise (i : ι) (v : ℕ+ →₀ ℕ) :
    (J).vertex i 2 v = π (h i) * (J).vertex i 1 v := by
  simp only [GiventalGraphAction.Factors.truncate, factors]
  ring

private theorem vertex_lower (i : ι) :
    (J).vertex i 0 κ = π (g i) * (J).vertex i 1 κ := by
  have hrec : π (g i) * π (h i) = 1 := (mul_comm ..).trans ((laws c).reciprocal i)
  simp only [GiventalGraphAction.Factors.truncate, factors, pow_zero, pow_one, mul_one,
    hrec, one_mul]

private theorem leg_base (i t : ι) :
    (J).leg 0 i (Pi.single t 1) = if i = t then 1 else 0 := by
  change (factors c).leg 0 i (Pi.single t 1) = _
  rw [leg_zero, Pi.single_apply]
  split <;> simp only [map_one, map_zero]

private theorem leg_succ (p : ℕ) (i t : ι) :
    (J).leg (p+1) i (Pi.single t 1) = -((J).edge p 0 i t * π (g t)) := by
  have hsum := GiventalUnitBoundary.rational_tail_power c p i (Pi.single t 1)
  change (J).leg (p+1) i (Pi.single t 1) +
    ∑ j, (J).edge p 0 i j * (J).vertex j 0 0 * (J).leg 0 j (Pi.single t 1) = 0 at hsum
  simp only [vertex_zero, leg_base, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

private theorem rational_color (i t : ι) :
    (∑ j, (bridge J (e t) i j + nodes J (e t) i j)) =
      bridge J (e t) i t + nodes J (e t) i t := by
  apply Finset.sum_eq_single_of_mem t (Finset.mem_univ _)
  intro j _ hj
  simp only [bridge, nodes, leg_base, if_neg hj, mul_zero, zero_mul, add_zero]

/-- The two flags at color t meet the elliptic summand at i. The
mixed term from the two first-order legs survives for all t. -/
private theorem color (i t : ι) :
    π (h t) * (smooth J (e t) i + loop J (e t) i +
      ∑ j, (bridge J (e t) i j + nodes J (e t) i j)) =
    (if i = t then oneVertex J handleMass i + 2 * (J).edge 1 0 i i else 0) +
      π (g t) * (J).edge 0 0 i t * (J).edge 0 0 i t + twoVertices J handleMass i t := by
  rw [rational_color]
  simp only [smooth, loop, bridge, nodes, oneVertex, twoVertices, leg_base,
    leg_succ c hn 0, leg_succ c hn 1, vertex_raise, vertex_lower, vertex_zero, vertex_one]
  simp only [show handleMass 0 = 1 by decide +kernel, show handleMass 1 = 3 by decide +kernel,
    show handleMass 2 = 1 by decide +kernel, show handleMass 3 = 1 by decide +kernel,
    show handleMass 4 / 2 = 8 by decide +kernel, show handleMass 5 = 20 by decide +kernel,
    show handleMass 6 / 2 = 12 by decide +kernel, show handleMass 7 / 8 = -12 by decide +kernel,
    map_one, map_neg, map_ofNat, if_true]
  -- At equal colors the parallel pair also contributes. In either case
  -- the inverse norm cancels the norm on the old legs and rational end.
  by_cases ht : i = t
  · subst t
    simp only [if_true]
    linear_combination
      (9 * (J).vertex i 1 κ * (J).edge 0 0 i i + 23 * (J).edge 1 0 i i +
        π (g i) * (J).edge 0 0 i i ^ 2) * (laws c).reciprocal i
  · simp only [if_neg ht]
    linear_combination
      (π (g t) * (J).edge 0 0 i t ^ 2 + (J).vertex i 1 κ * (J).edge 0 0 i t +
        (J).edge 1 0 i t + 12 * π (g i) * (J).edge 0 0 i i * (J).edge 0 0 i t) *
        (laws c).reciprocal t

/-- The handle pulls the unmarked genus-two columns back to the
two-marked elliptic contraction with both labels set to the node color.
Both masses are scaled by 24, and each graph symmetry occurs once. -/
theorem contract (a : Fin 0 → ι → NovikovSeries D K) :
    ∑ r, algebraMap ℚ (Coefficients D K E) (handleMass r) *
        (J).stratumCoefficient (AdmcyclesGenusTwo.columns r) a =
      ∑ t, π (h t) * ∑ i, (smooth J (e t) i + loop J (e t) i +
        ∑ j, (bridge J (e t) i j + nodes J (e t) i j)) := by
  rw [GiventalGenusTwoContraction.contract]
  simp only [Finset.mul_sum, color]
  rw [Finset.sum_comm (f := fun t i ↦
    (if i = t then oneVertex J handleMass i + 2 * (J).edge 1 0 i i else 0) +
      π (g t) * (J).edge 0 0 i t * (J).edge 0 0 i t + twoVertices J handleMass i t)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
    if_pos (Finset.mem_univ i)]
  have hdiag : 2 * (J).edge 1 0 i i =
      -(∑ t, π (g t) * (J).edge 0 0 i t * (J).edge 0 0 i t) := by
    rw [two_mul]
    exact edge_one_add c hn i i
  rw [hdiag, add_assoc _ (-_) _, neg_add_cancel, add_zero]

/-- Equality in the two raw decorated graph frames. The handle branches
both receive the same idempotent before the inverse metric is applied. -/
theorem columns_eq (a : Fin 0 → ι → NovikovSeries D K) :
    ∑ r, algebraMap ℚ (Coefficients D K E) (handleMass r) *
        (J).stratumCoefficient (AdmcyclesGenusTwo.columns r) a =
      ∑ t, π (h t) * ∑ r,
        algebraMap ℚ (Coefficients D K E) (EllipticPairTopContraction.mass r) *
          (J).stratumCoefficient (EllipticPairTopFrame.columns r) (e t) := by
  simp only [EllipticPairTopContraction.contract, contract]

end AxiomaticGW.GKM.GiventalGenusTwoTrace
