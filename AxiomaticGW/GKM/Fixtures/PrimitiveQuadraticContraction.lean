/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairQuadraticTrace
public import AxiomaticGW.GKM.Fixtures.EllipticPairTopContraction
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticContractionFactors

/-! # The full quadratic trace at a finite energy bound

Contract the decorated graph coefficients before extracting any curve
class. On every internal edge the inverse norm meets the norm of a
rational vertex. The parallel edges use opposite orientations.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM
open EquivariantCoefficients GiventalNovikovEdge Matrix
open GiventalNovikovGraphAction (factors leg_zero)
open BlowupQuantumIdempotents (Index)
open EllipticPairTopFrame (columns)
open EllipticPairTopContraction

namespace SurfaceQuadratic
open QuadraticContraction

variable (X : SurfaceTarget) {E : ℕ}
    {g h : Index X → NovikovSeries X.effective Coefficient}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (jet : GiventalNovikovJet.Certified X.effective E 2 g h R T)
    (A B : Index X → NovikovSeries X.effective Coefficient)

/-- Rational graph masses are constants in the finite energy window. -/
local instance quadraticTraceRat : Algebra ℚ (Coefficients X.effective Coefficient E) :=
  rationalAlgebra X.effective Coefficient E

local notation "π" => project X.effective E
local notation "J" => factors jet
local notation "L" => projectedLoop X E R
local notation "C" => projectedCorrection X E R

private theorem first_leg (i : Index X) :
    (J).leg 1 i A = -(∑ j, L i j * π (A j)) :=
  GiventalUnitBoundary.leg_one jet (by decide) i A

include jet in
private theorem cancel (i : Index X) :
    π (g i) * π (h i) = 1 :=
  (mul_comm ..).trans (reciprocal X jet i)

private theorem loop_eq (i : Index X) :
    EllipticPairTopContraction.loop J ![A, B] i =
      12 * L i i * ((∑ j, L i j) * π (A i) * π (B i) +
        (J).leg 1 i A * π (B i) + (J).leg 1 i B * π (A i)) +
      24 * C i i * π (A i) * π (B i) := by
  simp only [EllipticPairTopContraction.loop, vertex_kappa, vertex_empty,
    cons_val_zero, cons_val_one, leg_zero, edge_zero, edge_one, pow_zero, mul_one]
  linear_combination (12 * L i i * ((∑ j, L i j) * π (A i) * π (B i) +
      (J).leg 1 i A * π (B i) + (J).leg 1 i B * π (A i)) +
    24 * C i i * π (A i) * π (B i)) * cancel X jet i

private theorem bridge_eq (i j : Index X) :
    bridge J ![A, B] i j =
      ((∑ k, L i k) * L i j + C i j) * π (A j) * π (B j) := by
  simp only [bridge, vertex_kappa, vertex_empty, cons_val_zero, cons_val_one, leg_zero,
    edge_zero, edge_one, pow_zero, pow_one, mul_one, cancel X jet, one_mul]
  rw [add_mul, mul_assoc (C i j), reciprocal X jet, mul_one,
    mul_assoc (∑ k, L i k), mul_assoc (L i j), reciprocal X jet, mul_one, mul_assoc]

private theorem nodes_eq (i j : Index X) :
    nodes J ![A, B] i j =
      12 * (L i i * L i j * π (A j) * π (B j) + L i j * L j i * π (A i) * π (B j)) := by
  simp only [nodes, vertex_empty, cons_val_zero, cons_val_one, leg_zero, edge_zero,
    pow_zero, mul_one]
  calc
    _ = (π (g i) * π (h i)) *
      (π (g j) * π (h j)) *
      (12 * (L i i * L i j * π (A j) * π (B j) + L i j * L j i * π (A i) * π (B j))) := by ring
    _ = _ := by rw [cancel X jet, cancel X jet, one_mul, one_mul]

/-- The nineteen weighted graph coefficients are precisely the quadratic
trace of the projected packet. The inputs may move with the curve class. -/
theorem quadratic_contraction :
    (∑ r, algebraMap ℚ (Coefficients X.effective Coefficient E) (mass r) *
      (J).stratumCoefficient (columns r) ![A, B]) =
    EllipticPairQuadraticTrace.contraction L C (fun i ↦ π (A i)) (fun i ↦ π (B i)) := by
  rw [contract, EllipticPairQuadraticTrace.contraction]
  apply Finset.sum_congr rfl
  intro i _
  rw [loop_eq]
  simp only [bridge_eq, nodes_eq, smooth, cons_val_zero, cons_val_one, vertex_pair,
    vertex_kappa, vertex_empty, pow_one, cancel X jet, one_mul, leg_zero, first_leg, leg_two]
  ring

end SurfaceQuadratic

namespace PrimitiveNovikovWindow

variable (X : SurfaceTarget) (A B : Index X → NovikovSeries X.effective Coefficient)

/-- Rational graph masses are constants in the first energy window. -/
local instance primitiveQuadraticContractionRat : Algebra ℚ (Window X Coefficient) :=
  rationalAlgebra X.effective Coefficient (bound X)

local notation "π" => project X.effective (bound X)
local notation "J" => factors (certified_two X)
local notation "L" => projectedLoop X
local notation "C" => projectedCorrection X

/-- Specialization of the full quadratic trace to the first positive energy window. -/
theorem quadratic_contraction :
    (∑ r, algebraMap ℚ (Window X Coefficient) (mass r) *
      (J).stratumCoefficient (columns r) ![A, B]) =
    EllipticPairQuadraticTrace.contraction L C (fun i ↦ π (A i)) (fun i ↦ π (B i)) :=
  SurfaceQuadratic.quadratic_contraction X (certified_two X) A B

end PrimitiveNovikovWindow
end AxiomaticGW.GKM
