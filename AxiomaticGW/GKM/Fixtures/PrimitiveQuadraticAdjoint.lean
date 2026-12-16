/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticContractionFactors

/-! # The adjoint of the projected quadratic correction

The signed adjoint determines both inverse-leg coefficients on each projector.
Lowering the free index cancels its inverse norm. At order two the sum of
the lowered corrections is the negative metric contraction of the linear legs.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM

open EquivariantCoefficients GiventalNovikovGraphAction GiventalNovikovEdge
open BlowupQuantumIdempotents (Index)

namespace SurfaceQuadratic

variable (X : SurfaceTarget) {E : ℕ}
    {g h : Index X → NovikovSeries X.effective Coefficient}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (jet : GiventalNovikovJet.Certified X.effective E 2 g h R T)

local notation "π" => project X.effective E
local notation "G" => (fun i ↦ π (g i))
local notation "L" => projectedLoop X E R
local notation "C" => projectedCorrection X E R

include jet

/-- The linear projected loop is self-adjoint for the moving norms. -/
theorem projectedLoop_adjoint (i j : Index X) :
    G i * L i j = G j * L j i := by
  have eq := GiventalUnitBoundary.leg_one jet (by decide) i (Pi.single j 1)
  simp only [factors, Pi.single_apply, apply_ite (π), map_zero, map_one, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, inverseLeg] at eq
  rw [projectedLoop, Matrix.map_apply, Matrix.map_apply]
  linear_combination G i * eq +
    (G j * π (R 1 j i)) * QuadraticContraction.reciprocal X jet i

/-- Polarized quadratic identity for the negative second inverse-leg coefficient.
The two mixed linear legs meet at a vertex with norm `G k`. -/
theorem projectedCorrection_adjoint (i j : Index X) :
    G i * C i j + G j * C j i + ∑ k, G k * L k i * L k j = 0 := by
  have eq := QuadraticContraction.leg_two X jet i (Pi.single j 1)
  simp only [factors, Pi.single_apply, apply_ite (π), map_zero, map_one, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, inverseLeg] at eq
  have square : ∑ k, G k * L k i * L k j = G j * (L * L) j i := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, projectedLoop_adjoint X jet j k, mul_right_comm]
  rw [square]
  simp only [projectedCorrection, Matrix.sub_apply, Matrix.map_apply] at eq ⊢
  linear_combination G i * eq -
    (G j * π (R 2 j i)) * QuadraticContraction.reciprocal X jet i

end SurfaceQuadratic

namespace PrimitiveNovikovWindow

/-! ## Specialization to the first positive window -/

variable (X : SurfaceTarget)
local notation "π" => project X.effective (bound X)
local notation "g" => (fun i ↦ π (seriesNorm X i))
local notation "L" => projectedLoop X
local notation "C" => projectedCorrection X

/-- The linear projected loop is self-adjoint for the moving norms. -/
theorem projectedLoop_adjoint (i j : Index X) :
    g i * L i j = g j * L j i :=
  SurfaceQuadratic.projectedLoop_adjoint X (certified_two X) i j

/-- Polarized quadratic identity for the negative second inverse-leg coefficient.
The two mixed linear legs meet at a vertex with norm `g k`. -/
theorem projectedCorrection_adjoint (i j : Index X) :
    g i * C i j + g j * C j i + ∑ k, g k * L k i * L k j = 0 :=
  SurfaceQuadratic.projectedCorrection_adjoint X (certified_two X) i j

end PrimitiveNovikovWindow
end AxiomaticGW.GKM
