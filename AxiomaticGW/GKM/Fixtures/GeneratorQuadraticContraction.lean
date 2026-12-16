/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GeneratorQuadraticFactors
public import AxiomaticGW.GKM.Fixtures.EllipticPairQuadraticAlgebra
public import AxiomaticGW.GKM.Fixtures.EllipticPairTopContraction

/-! # Elliptic quadratic contraction after generator projection

Evaluate the nineteen weighted coefficients directly in the projected ring.
The rational vertex cancels the inverse norm on the adjoining flag. The
self-loop and the parallel edges use their separate endpoint assignments.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GeneratorProjection

open Matrix EllipticPairTopContraction
open EllipticPairTopFrame (columns)
open SmallQuantumGeneratorComparison (generator)
open BlowupQuantumIdempotents (Direction)

variable (X : SurfaceTarget) (K : Type*) [CommRing K] [Algebra ℚ K] (d : Direction X)
    {E : ℕ} (hb : generator X d ∈ X.effective.bounded E)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g h : ι → NovikovSeries X.effective K}
    {R : ℕ → Matrix ι ι (NovikovSeries X.effective K)}
    {T : ℕ → ι → NovikovSeries X.effective K}
    (jet : GiventalNovikovJet.Certified X.effective E 2 g h R T)
    (A B : ι → DualNumber K)

local notation "ε" => extract X K d
local notation "L" => (Matrix.map (R 1) ε)
local notation "D" => (Matrix.map (R 2) ε - L * L)
local notation "J" => factors X K d hb jet

omit [Algebra ℚ K] in
include hb jet in
private theorem cancel (i : ι) : ε (g i) * ε (h i) = 1 :=
  (mul_comm ..).trans ((laws X K d hb jet).reciprocal i)

private theorem loop_eq (i : ι) :
    loop J ![A, B] i =
      12 * ε (R 1 i i) * ((∑ j, ε (R 1 i j)) * A i * B i +
        (J).leg 1 i A * B i + (J).leg 1 i B * A i) + 24 * D i i * A i * B i := by
  simp only [loop, vertex_kappa, vertex_empty, cons_val_zero, cons_val_one, leg_zero,
    edge_zero, edge_one, pow_zero, mul_one]
  linear_combination (12 * ε (R 1 i i) * ((∑ j, ε (R 1 i j)) * A i * B i +
    (J).leg 1 i A * B i + (J).leg 1 i B * A i) + 24 * D i i * A i * B i) * cancel X K d hb jet i

private theorem bridge_eq (i j : ι) :
    bridge J ![A, B] i j =
      ((∑ k, ε (R 1 i k)) * ε (R 1 i j) + D i j) * A j * B j := by
  simp only [bridge, vertex_kappa, vertex_empty, cons_val_zero, cons_val_one, leg_zero,
    edge_zero, edge_one, pow_zero, pow_one, mul_one, cancel X K d hb jet, one_mul]
  rw [add_mul, mul_assoc (D i j), (laws X K d hb jet).reciprocal, mul_one,
    mul_assoc (∑ k, ε (R 1 i k)), mul_assoc (ε (R 1 i j)), (laws X K d hb jet).reciprocal,
    mul_one, mul_assoc]

private theorem nodes_eq (i j : ι) :
    nodes J ![A, B] i j =
      12 * (ε (R 1 i i) * ε (R 1 i j) * A j * B j + ε (R 1 i j) * ε (R 1 j i) * A i * B j) := by
  simp only [nodes, vertex_empty, cons_val_zero, cons_val_one, leg_zero, edge_zero,
    pow_zero, mul_one]
  calc
    _ = (ε (g i) * ε (h i)) * (ε (g j) * ε (h j)) *
      (12 * (ε (R 1 i i) * ε (R 1 i j) * A j * B j +
        ε (R 1 i j) * ε (R 1 j i) * A i * B j)) := by ring
    _ = _ := by rw [cancel X K d hb jet, cancel X K d hb jet, one_mul, one_mul]

/-- The weighted top stratum sum of any projected quadratic jet is the
quadratic trace in its two positive matrices and its two moving inputs. -/
theorem quadratic_contraction :
    (∑ r, algebraMap ℚ (DualNumber K) (mass r) * (J).stratumCoefficient (columns r) ![A, B]) =
      EllipticPairQuadraticTrace.contraction L D A B := by
  rw [contract, EllipticPairQuadraticTrace.contraction]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [loop_eq]
  simp only [bridge_eq, nodes_eq, smooth, cons_val_zero, cons_val_one, vertex_pair,
    vertex_kappa, vertex_empty, pow_one, cancel X K d hb jet, one_mul, leg_zero, leg_one,
    leg_two, Matrix.map_apply]
  ring

end AxiomaticGW.GKM.GeneratorProjection
