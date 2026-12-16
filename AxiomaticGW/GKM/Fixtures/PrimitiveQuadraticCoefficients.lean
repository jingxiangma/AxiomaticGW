/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticWindow

/-! # Reading the quadratic coefficients of a native primitive packet

The input column fixes the mixed Bernoulli term. The cubic correction to
the unit uses the actual Novikov splittings of the product of the loop and
the lower translation.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow
open EquivariantCoefficients SemisimpleCalibration Matrix
open BlowupQuantumIdempotents (Index)
open GiventalNovikovJet (quadraticTranslation linearTranslation)

variable (X : SurfaceTarget)

/-- The normalized resolvent advances by one inverse gap on a primitive wall.
The diagonal vanishes because the elliptic normalization fixes its linear
coefficient to zero and the pure quadratic coefficient is skew-adjoint. -/
theorem quadratic_from_linear (d : Fin (count X)) (i j : Index X) :
    quadraticSeries X i j (curve X d) =
      seriesLoop X i j (curve X d) * EllipticClassicalDiagonal.diagonal X j +
      seriesLoop X i j (curve X d) / gap X (direction X d) i j := by
  rw [quadratic_curve, seriesLoop, PrimitiveBlowupPacket.representative_curve,
    PrimitiveElliptic.linear_coefficient, Pi.zero_apply]
  by_cases h : i = j
  · subst j
    simp only [PrimitiveElliptic.linear_diagonal, Pi.zero_apply, zero_div,
      PrimitiveTaylorTranslation.offDiagonal, ↓reduceIte]
  · rw [PrimitiveElliptic.linear, Matrix.add_apply, diagonal_apply_ne _ h, add_zero,
      PrimitiveTaylorTranslation.offDiagonal, if_neg h, PrimitiveLoopTranslation.offDiagonal,
      if_neg h, CalibrationSpectrum.taylorCoefficient, div_div, pow_succ _ 2]

/-- The coefficient of the cubic translation as a finite sum over full classes. -/
theorem translation_three
    (L Q : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient))
    (i : Index X) (b : X.Curve) :
    quadraticTranslation X.effective L Q 3 i b =
      ∑ j, (Q i j b - ∑ s ∈ X.effective.splittings b,
        L i j s.1 * linearTranslation X.effective L 2 j s.2) := by
  change NovikovSeries.coeff X.effective b (((Q - L * L) *ᵥ 1) i) = _
  rw [sub_mulVec, ← mulVec_mulVec, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]
  congr 1
  · simp only [mulVec, dotProduct, Pi.one_apply, mul_one, map_sum, NovikovSeries.coeff_apply]
  · rw [mulVec, dotProduct, map_sum]
    rfl

end AxiomaticGW.GKM.PrimitiveNovikovWindow
