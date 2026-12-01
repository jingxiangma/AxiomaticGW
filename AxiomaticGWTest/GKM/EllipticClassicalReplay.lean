/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticClassicalReplay

/-! # Classical elliptic primary and cotangent coefficients on rational surfaces -/

@[expose] public section
namespace AxiomaticGWTest.GKM.EllipticClassicalReplay
open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients
open EquivariantCalibrationReplay (request)
open AxiomaticGW.GKM.EllipticClassicalReplay

/-- The point-class primary on the plane vanishes at the origin with nonzero character terms. -/
theorem plane_point : primary .plane ((request .plane).restrictions.col 2) = (2*y - x) / 24 ∧
    Specializes (Plane.equivariant 0 2) 0 := by
  refine ⟨(Plane.primary_accepted 2).trans ?_, Plane.specializes 0 2⟩
  norm_num [Plane.equivariant, Plane.numerators, Plane.denominators, embed_C, embed_X_zero,
    embed_X_one]
  ring

/-- The two exceptional cotangent insertions have different character polynomials and the
same ordinary value. The trace of the unit counts all five torus fixed points. -/
theorem exceptional_cotangents :
    cotangent .blowupTwo ((request .blowupTwo).restrictions.col 0) = 5 / 24 ∧
    cotangent .blowupTwo ((request .blowupTwo).restrictions.col 2) -
      cotangent .blowupTwo ((request .blowupTwo).restrictions.col 3) = x / 8 ∧
    (x / 8 : Coefficient) ≠ 0 := by
  rw [TwoBlowups.cotangent_accepted 0, TwoBlowups.cotangent_accepted 2,
    TwoBlowups.cotangent_accepted 3]
  refine ⟨?_, ?_, div_ne_zero x_ne_zero (by norm_num)⟩
  · norm_num [TwoBlowups.equivariant, TwoBlowups.numerators, TwoBlowups.denominators, embed_C]
  · norm_num [TwoBlowups.equivariant, TwoBlowups.numerators, TwoBlowups.denominators,
      embed_C, embed_X_zero, embed_X_one]
    ring

end AxiomaticGWTest.GKM.EllipticClassicalReplay
