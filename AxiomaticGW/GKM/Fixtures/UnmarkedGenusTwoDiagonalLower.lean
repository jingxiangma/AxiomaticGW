/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoDiagonal
public import AxiomaticGW.GKM.GiventalGenusTwoFrame

/-! # Unmarked genus-two Bernoulli weights through codimension two

The four lower strata and eight quadratic columns use the raw graph
normalization. In particular a single flag decoration breaks the loop
symmetry, whereas the two undecorated loops have symmetry order eight.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.UnmarkedGenusTwoDiagonal

open EquivariantCoefficients EquivariantCalibrationReplay GiventalGraphAction
open BlowupQuantumIdempotents (Index)
open ClassicalBernoulliLoop (certifiedJet)
open EllipticClassicalDiagonal (diagonal)
open GenusTwoClassicalCubic (cubicLog vertex flag)
open GiventalGenusTwoBoundary (unit kappa irr sep)
open GiventalNodeFactorization
open GiventalEllipticTwoFrame (handleStable)
open AdmcyclesGenusTwo DecoratedStableGraph StrataModule

private def small : Fin 4 → DecoratedStableGraph (Fin 0) :=
  ![oneVertex 2 _ (GiventalGenusTwoHandle.stable _) 0 0,
    oneVertex 2 _ (GiventalGenusTwoHandle.stable _) (Finsupp.single 1 1) 0,
    (loop (GiventalGenusTwoHandle.flagsStable (Fin 0))).graph,
    (bridge handleStable handleStable).graph.relabel finSumFinEquiv]

private theorem small_genus (r : Fin 4) : (small r).graph.totalGenus = 2 := by
  fin_cases r <;> decide +kernel

private theorem small_eq (r : Fin 4) :
    TautologicalStratum.mk (small r) (small_genus r) = GiventalGenusTwoBoundary.lower r := by
  fin_cases r <;> rfl

private theorem small_profile (r : Fin 4) : profile (small r) =
    ![⟨[(2,0,0,0)],[],1⟩, ⟨[(2,1,0,0)],[],1⟩, ⟨[(1,0,0,0)],[(0,0)],2⟩,
      ⟨[(1,0,0,0),(1,0,0,0)],[(0,0)],2⟩] r := by
  have h : (Finsupp.single 1 1 : ℕ+ →₀ ℕ) = kappaVector 1 ![1] := by
    have hk : (fun i ↦ (Finsupp.single 1 1 : ℕ+ →₀ ℕ) (kappaIndex 1 i)) = ![1] := by
      funext i
      fin_cases i
      exact Finsupp.single_eq_same
    rw [← hk, kappaVector_truncate]
    exact fun _ hi ↦ Finsupp.single_eq_of_ne (ne_of_gt hi)
  rw [small, h]
  fin_cases r <;> decide +kernel

private def quad : Fin 8 → DecoratedStableGraph (Fin 0) :=
  ![toDecoration graph0Candidate graph0Valid graph0Exponents,
    toDecoration graph1Candidate graph1Valid graph1Exponents,
    toDecoration graph2Candidate graph2Valid graph2Exponents,
    toDecoration graph3Candidate graph3Valid graph3Exponents,
    toDecoration graph4Candidate graph4Valid graph4Exponents,
    toDecoration graph5Candidate graph5Valid graph5Exponents,
    toDecoration graph6Candidate graph6Valid graph6Exponents,
    toDecoration graph7Candidate graph7Valid graph7Exponents]

private theorem quad_genus (r : Fin 8) : (quad r).graph.totalGenus = 2 := by
  fin_cases r <;> decide +kernel

private theorem quad_eq (r : Fin 8) :
    TautologicalStratum.mk (quad r) (quad_genus r) = columns r := by
  fin_cases r <;> rfl

private theorem quad_profile (r : Fin 8) : profile (quad r) =
    ![⟨[(2,0,1,0)],[],1⟩, ⟨[(2,2,0,0)],[],1⟩,
      ⟨[(1,1,0,0),(1,0,0,0)],[(0,0)],1⟩, ⟨[(1,0,0,0),(1,0,0,0)],[(1,0)],1⟩,
      ⟨[(1,1,0,0)],[(0,0)],2⟩, ⟨[(1,0,0,0)],[(1,0)],1⟩,
      ⟨[(0,0,0,0),(1,0,0,0)],[(0,0),(0,0)],2⟩, ⟨[(0,0,0,0)],[(0,0),(0,0)],8⟩] r := by
  simp only [quad, toDecoration_eq_mk]
  fin_cases r <;> decide +kernel

private theorem small_weight (e b c : Coefficient) (he : e ≠ 0) (r : Fin 4) :
    weight e b c (profile (small r)) = ![e, e*b, e*b/2, e*b/2] r := by
  rw [small_profile]
  fin_cases r <;> norm_num [weight, vertex, flag, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] <;>
    field_simp

private theorem quad_weight (e b c : Coefficient) (he : e ≠ 0) (r : Fin 8) :
    weight e b c (profile (quad r)) =
      e * b ^ 2 * ![0, 1/2, 1, -(1/2), 1/2, -(1/2), 1/2, 1/8] r := by
  rw [quad_profile]
  fin_cases r <;> norm_num [weight, vertex, flag, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] <;>
    field_simp

variable (X : SurfaceTarget) (a : Fin 0 → Index X → Coefficient)
    {C : StableCurveCohomology Coefficient} (Z : StrataRealization C 2 (Fin 0))

local notation "J" => factors (certifiedJet X 3)

private theorem euler_ne (i : Index X) : (request X).euler i ≠ 0 := by
  have h := (accepted X).euler_ne_zero i
  rw [(accepted X).euler_eq] at h
  exact h

/-- The unmarked fundamental and divisor terms of the classical graph sum.
The two raw boundary divisors each occur with symmetry factor one half. -/
theorem lower :
    ∑ r, (J).stratumCoefficient (GiventalGenusTwoBoundary.lower r) a •
      Z.map (basis (GiventalGenusTwoBoundary.lower r)) =
    ∑ i, (request X).euler i • (Z.map (basis unit) + diagonal X i •
      (Z.map (basis kappa) + (1/2 : Coefficient) •
        (Z.map (basis irr) + Z.map (basis sep)))) := by
  have hw (r : Fin 4) : (J).stratumCoefficient (GiventalGenusTwoBoundary.lower r) a =
      ∑ i, weight ((request X).euler i) (diagonal X i) (cubicLog X i) (profile (small r)) := by
    rw [← small_eq, coefficient_eq X a (small r) (small_genus r)]
    apply le_trans _ (show 1 ≤ 3 by decide)
    change (TautologicalStratum.mk (small r) (small_genus r)).codimension ≤ 1
    rw [small_eq, ← TautologicalStratum.mem_boundedStrata,
      ← GiventalGenusTwoBoundary.lower_complete]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
  simp only [hw, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [small_weight _ _ _ (euler_ne X i), Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, GiventalGenusTwoBoundary.lower, Matrix.cons_val_zero,
    Matrix.cons_val_succ, smul_add, smul_smul, mul_assoc, div_eq_mul_inv, one_mul]

/-- Quadratic class in the raw ordered columns. The single κ₂ term has
zero weight for a Bernoulli loop with odd logarithm. -/
def quadraticClass : C.H 2 (Fin 0) :=
  let col (r : Fin 8) := Z.map (basis (columns r))
  (1/2 : Coefficient) • col 1 + col 2 - (1/2 : Coefficient) • col 3 +
    (1/2 : Coefficient) • col 4 - (1/2 : Coefficient) • col 5 +
    (1/2 : Coefficient) • col 6 + (1/8 : Coefficient) • col 7

/-- The complete degree-two part uses a common Euler and squared linear
factor at each fixed point. -/
theorem quadratic :
    ∑ r, (J).stratumCoefficient (columns r) a • Z.map (basis (columns r)) =
      ∑ i, ((request X).euler i * diagonal X i ^ 2) • quadraticClass Z := by
  have hw (r : Fin 8) : (J).stratumCoefficient (columns r) a =
      ∑ i, weight ((request X).euler i) (diagonal X i) (cubicLog X i) (profile (quad r)) := by
    have hd := columns_codimension r
    rw [← quad_eq, TautologicalStratum.codimension_mk] at hd
    rw [← quad_eq, coefficient_eq X a (quad r) (quad_genus r) (by omega)]
  simp only [hw, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [quad_weight _ _ _ (euler_ne X i), Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, quadraticClass,
    mul_smul, zero_smul, smul_zero, zero_add, one_smul, neg_smul, sub_eq_add_neg, smul_neg,
    smul_add, add_assoc]
  rfl

end AxiomaticGW.GKM.UnmarkedGenusTwoDiagonal
