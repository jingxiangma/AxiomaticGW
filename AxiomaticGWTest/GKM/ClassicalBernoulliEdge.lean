/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.ClassicalBernoulliEdge
public import AxiomaticGW.GKM.Fixtures.ClassicalBernoulliTaylor

/-! # Ordered cotangent flags at the plane fixed point with tangent characters y and x -/

@[expose] public section
namespace AxiomaticGWTest.GKM.ClassicalBernoulliEdge
open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients
open ClassicalBernoulliLoop PowerSeries

/-- The unnormalized Euler factor is retained at the trivial and first cotangent
orders of the edge, including the symmetry under flag exchange. -/
theorem plane_origin :
    coeff 0 (coeff 0 (bivector .plane 0)) = -(x+y)/12 ∧
    coeff 0 (coeff 1 (bivector .plane 0)) = -(x+y)^2 / (288*x*y) := by
  rw [constant_bivector, (first_flags .plane 0).2, (first_flags .plane 0).1]
  change -((x+y)/(x*y))/12 * (x*y) = _ ∧
    -(x*y * (-((x+y)/(x*y))/12)^2 / 2) = _
  constructor
  · field_simp [x_ne_zero, y_ne_zero]
  · field_simp [x_ne_zero, y_ne_zero]
    ring

/-- The cubic jet for distinct rational tangent weights retains both the cubic
Bernoulli logarithm and the cube of its first coefficient. -/
example : taylor (1 : ℚ) 2 3 = 43 / 15360 := by decide +kernel

end AxiomaticGWTest.GKM.ClassicalBernoulliEdge
