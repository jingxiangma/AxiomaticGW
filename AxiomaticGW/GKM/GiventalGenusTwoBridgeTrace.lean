/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGenusTwoContraction
public import AxiomaticGW.GKM.GiventalGenusTwoTraceEdge
public import AxiomaticGW.GKM.GiventalGenusTwoRelations
public import AxiomaticGW.GKM.GiventalBoundaryPrecision
public import AxiomaticGW.GKM.GiventalQuadraticTranslation
public import AxiomaticGW.GKM.SurfaceGenusTwoSeparatingWeights

/-! # Separating genus-two trace in the finite-energy ring

The raw degree-two masses of the ordered bridge give the square of
the elliptic correction, contracted with one moving inverse norm. The
interior edge equation accounts for the product of the two inverse legs.
All multiplications take place before extracting a curve coefficient.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoBoundary

open GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
open GiventalNodeFactorization GiventalUnitBoundary
open GiventalGraphAction (Factors translation translation_square
  translation_zero translation_single_one)
open GiventalGenusTwoSeparating (elliptic)

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    [Algebra ℚ K] {g h : ι → NovikovSeries D K}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (c : Certified D E n g h R T) (hn : 2 ≤ n)

attribute [local instance] GiventalNovikovEdge.rationalAlgebra

local notation "π" => project D E
local notation "L" => Matrix.map (R 1) (project D E)
local notation "J" => Factors.truncate (factors c) hn

open GiventalGenusTwoContraction

/-- Translation and the self-loop at a single elliptic component. -/
private def contribution (M : Matrix ι ι K) (i : ι) : K :=
  (∑ j, M i j) + 12 * M i i

include c in
omit [Algebra ℚ K] in
private theorem norm (i : ι) : π (g i) * π (h i) = 1 := by
  rw [mul_comm]
  exact (laws c).reciprocal i

private theorem one (i : ι) :
    oneVertex J separatingMass i = π (h i) * contribution L i ^ 2 := by
  have hs : 2 * translation (fun n j ↦ π (T n j)) i (Finsupp.single 1 2) =
      (∑ j, π (R 1 i j)) ^ 2 := by
    rw [translation_square, translation_two c (by omega)]
  have hi := norm c i
  simp only [oneVertex, Factors.truncate, edge_eq_bivector c, bivector, map_mul]
  simp only [factors, translation_zero, translation_single_one, translation_two c (by omega),
    pow_zero, pow_one, hi, one_mul, mul_one, contribution, Matrix.map_apply]
  simp only [show separatingMass 0 = 0 by rfl, show separatingMass 1 = 2 by rfl,
    show separatingMass 4 / 2 = 24 by decide +kernel, show separatingMass 5 = 0 by rfl,
    show separatingMass 7 / 8 = 144 by decide +kernel, map_zero, map_ofNat, zero_mul,
    add_zero, zero_add]
  linear_combination π (h i) * hs +
    (2 * π (h i) * translation (fun n j ↦ π (T n j)) i (Finsupp.single 1 2) +
      144 * π (h i) * π (R 1 i i) ^ 2) * hi

private theorem two (i j : ι) :
    twoVertices J separatingMass i j =
      -2 * (contribution L i * (factors c).edge 0 0 i j + (factors c).edge 1 0 i j) := by
  have hi := norm c i
  have hj := norm c j
  simp only [twoVertices, Factors.truncate, edge_eq_bivector c, bivector, map_mul]
  generalize (factors c).edge 1 0 i j = y
  simp only [factors, translation_zero, translation_single_one, translation_two c (by omega),
    pow_zero, pow_one, hi, hj, one_mul, mul_one, contribution, Matrix.map_apply]
  simp only [show separatingMass 2 = -2 by rfl, show separatingMass 3 = -2 by rfl,
    show separatingMass 6 / 2 = -24 by decide +kernel, map_neg, map_ofNat]
  linear_combination -24 * π (R 1 i i) * π (h i) * π (R 1 j i) * hi

private theorem leading (i j : ι) : (factors c).edge 0 0 i j = π (h i) * L j i := by
  rw [edge_eq_bivector c, bivector, map_mul, Matrix.map_apply]

include hn in
private theorem edge_sum :
    -2 * (∑ i, ∑ j, (factors c).edge 1 0 i j) =
      ∑ t, π (h t) * (∑ i, L i t) ^ 2 := by
  have h₁ (i j : ι) : (factors c).edge 1 0 i j + (factors c).edge 1 0 j i =
      -(∑ t, π (h t) * L i t * L j t) := by
    rw [GiventalGenusTwoTrace.edge_one_add c hn]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [(factors c).swap 0 0 (by omega) i t, (factors c).swap 0 0 (by omega) j t,
      leading, leading]
    linear_combination π (h t) * L i t * L j t * norm c t
  calc
    _ = -(∑ i, ∑ j, ((factors c).edge 1 0 i j + (factors c).edge 1 0 j i)) := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun j i ↦ (factors c).edge 1 0 i j)]
      ring
    _ = ∑ i, ∑ j, ∑ t, π (h t) * L i t * L j t := by
      simp only [h₁, Finset.sum_neg_distrib, neg_neg]
    _ = _ := by
      simp_rw [show ∀ i, (∑ j, ∑ t, π (h t) * L i t * L j t) =
        ∑ t, ∑ j, π (h t) * L i t * L j t from fun i ↦ Finset.sum_comm]
      rw [Finset.sum_comm]
      simp only [sq, ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

/-- The separating mass of the full ambient quadratic sector is precisely
the product of the two elliptic corrections with a single inverse metric. -/
theorem separating_trace (a : Fin 0 → ι → NovikovSeries D K) :
    (∑ r, algebraMap ℚ _ (separatingMass r) *
        (J).stratumCoefficient (AdmcyclesGenusTwo.columns r) a) =
      ∑ i, π (h i) * elliptic L i ^ 2 := by
  rw [contract]
  simp only [one, two, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
    edge_sum c hn, leading]
  rw [Finset.mul_sum _ _ (-2), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [elliptic, contribution]
  ring

end AxiomaticGW.GKM.GiventalGenusTwoBoundary
