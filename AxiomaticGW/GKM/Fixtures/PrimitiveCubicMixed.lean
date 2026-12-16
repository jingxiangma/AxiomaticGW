/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicLoop

/-! # The mixed two-flag coefficient of the primitive cubic loop

With one cotangent on each flag, the linear times quadratic product
retains a Bernoulli contribution at each endpoint. The input-column
quadratic Bernoulli factor cancels against the same term in the cubic.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicMixed

open Matrix
open BlowupQuantumIdempotents (Index Direction)
open PrimitiveElliptic (linear linearMatrix linear_constant linear_coefficient)
open PrimitiveQuadraticLoop (Mat quadratic quadratic_constant quadratic_coefficient)
open PrimitiveCubicLoop (cubic cubic_constant cubic_coefficient)
open EllipticClassicalDiagonal renaming diagonal → bernoulliOne
open GenusTwoClassicalCubic (cubicLog)
open PrimitiveTaylorTranslation (offDiagonal)

variable (X : SurfaceTarget)

/-- The mixed edge kernel before raising the second index by the inverse metric. -/
def kernel : Mat X := linearMatrix X 0 * quadratic X - cubic X

/-- The classical mixed coefficient is diagonal, including the odd cubic logarithm. -/
theorem classical (i j : Index X) :
    (kernel X i j).fst =
      Matrix.diagonal (fun k ↦ bernoulliOne X k ^ 3 / 3 - cubicLog X k) i j := by
  simp only [kernel, Matrix.sub_apply, TrivSqZeroExt.fst_sub, Matrix.mul_apply,
    TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul, linear_constant, quadratic_constant,
    cubic_constant, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  split <;> ring

/-- The primitive part uses both endpoints, with their difference multiplying
the second Taylor coefficient. -/
theorem primitive (d : Direction X) (i j : Index X) :
    (kernel X i j).snd d =
      bernoulliOne X i * bernoulliOne X j * linear X d 0 i j +
        (bernoulliOne X i - bernoulliOne X j) * offDiagonal X d 2 i j -
          offDiagonal X d 3 i j := by
  simp only [kernel, Matrix.sub_apply, TrivSqZeroExt.snd_sub, Pi.sub_apply, Matrix.mul_apply,
    TrivSqZeroExt.snd_sum, Finset.sum_apply, TrivSqZeroExt.snd_mul, op_smul_eq_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, linear_constant, linear_coefficient, Pi.zero_apply,
    quadratic_constant, quadratic_coefficient, cubic_coefficient, diagonal_apply, ite_mul,
    zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  ring

end AxiomaticGW.GKM.PrimitiveCubicMixed
