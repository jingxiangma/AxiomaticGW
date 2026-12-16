/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticTwoCoefficients

/-! # First-order coefficients on a genus-two handle cut

Both branch states are the same idempotent. A cotangent at either branch
picks out a diagonal inverse-leg entry. Translation sums a row, while the
rational tail sums a column after contracting its three-point metric.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoHandleCut

open GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
open GiventalEllipticTwoFrame TautologicalStratum
open GiventalNodeFactorization GiventalUnitBoundary
open GiventalGraphAction (Factors kappaDegree)

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    [Algebra ℚ K] {g h : ι → NovikovSeries D K}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (c : Certified D E n g h R T) (hn : 1 ≤ n)

attribute [local instance] GiventalNovikovEdge.rationalAlgebra
local notation "π" => project D E
local notation "e" i:arg => (fun _ : Fin 2 ↦ Pi.single i (1 : NovikovSeries D K))

private theorem leg (i j : ι) : (factors c).leg 0 j (Pi.single i 1) =
    if j = i then 1 else 0 := by
  rw [leg_zero, Pi.single_apply]
  split <;> simp only [map_one, map_zero]

private theorem empty_one (i : ι) : (factors c).vertex i 1 0 = 1 := by
  simp only [factors, GiventalGraphAction.translation_zero, pow_one, mul_one]
  exact (mul_comm ..).trans ((laws c).reciprocal i)

private theorem empty_zero (i : ι) : (factors c).vertex i 0 0 = π (g i) := by
  simp only [factors, GiventalGraphAction.translation_zero, pow_zero, mul_one]

private theorem undecorated (v : ℕ+ →₀ ℕ) (hv : kappaDegree v ≤ n) (i : ι) :
    (factors c).stratumCoefficient (oneVertex 1 _ stable v (fun _ ↦ 0)) (e i) =
      (factors c).vertex i 1 v := by
  rw [corolla_coefficient]
  · simp only [Fin.prod_univ_two, leg, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · simpa only [Finset.sum_const_zero, add_zero] using hv

/-- The undecorated elliptic vertex has weight one before inserting the inverse metric. -/
theorem unit_coeff (i : ι) :
    (factors c).stratumCoefficient (fundamental 1 _ stable) (e i) = 1 := by
  rw [fundamental, undecorated, empty_one]
  simp only [kappaDegree, Finsupp.sum_zero_index, Nat.zero_le]

include hn

private theorem edge (i j : ι) :
    (factors c).edge 0 0 i j * π (g j) = π (R 1 i j) := by
  rw [edge_eq_bivector, bivector_symmetric c hn, bivector, map_mul, mul_right_comm,
    (laws c).reciprocal, one_mul]

/-- Translation at the elliptic vertex gives the row of the linear loop. -/
theorem kappa_coeff (i : ι) :
    (factors c).stratumCoefficient (kappaGenerator 1 _ stable 1) (e i) =
      ∑ j, π (R 1 i j) := by
  have hd := (kappaGenerator_codimension 1 _ stable 1).le.trans hn
  rw [kappaGenerator, oneVertex_codimension] at hd
  simp only [Finset.sum_const_zero, add_zero] at hd
  rw [kappaGenerator, undecorated c _ hd]
  simp only [factors, translation_kappa_one, pow_one, translation_two c hn]
  rw [mul_comm (π (g i)), (laws c).reciprocal, one_mul]

/-- The other branch fixes the color of the first-order leg. -/
theorem psi_coeff (i : ι) (k : Fin 2) :
    (factors c).stratumCoefficient (psi k) (e i) = -π (R 1 i i) := by
  rw [psi, corolla_coefficient]
  · have he (j : ι) : (factors c).leg 1 j (Pi.single i 1) = -π (R 1 j i) := by
      rw [leg_one c hn]
      simp only [Pi.single_apply, apply_ite (π), map_one, map_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    fin_cases k <;>
      simp +decide only [Fin.prod_univ_two, Pi.single_apply, ↓reduceIte, empty_one, he,
        leg, ite_mul, mul_ite, mul_one, mul_zero, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ]
  · simpa only [kappaDegree, Finsupp.sum_zero_index, zero_add, Pi.single_apply,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] using hn

/-- The raw loop comes with its branch involution. -/
theorem irr_coeff (i : ι) :
    (factors c).stratumCoefficient irreducible (e i) =
      algebraMap ℚ (Coefficients D K E) (2 : ℚ)⁻¹ * π (R 1 i i) := by
  rw [irreducible, loop_coefficient _ hn]
  simp only [Fin.prod_univ_two, leg, empty_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, edge c hn]

/-- At the trivalent rational leaf the flags fix the second color. -/
theorem tail_coeff (i : ι) :
    (factors c).stratumCoefficient tail (e i) = ∑ j, π (R 1 j i) := by
  rw [tail, Factors.stratumCoefficient_relabel, bridge_coefficient _ hn, bridge_automorphisms]
  simp only [one_ne_zero, false_and, if_false, Nat.cast_one, inv_one, map_one, one_mul,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one, Fin.prod_univ_two, Function.comp_apply,
    empty_one, empty_zero, leg, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, edge c hn]

end AxiomaticGW.GKM.GiventalGenusTwoHandleCut
