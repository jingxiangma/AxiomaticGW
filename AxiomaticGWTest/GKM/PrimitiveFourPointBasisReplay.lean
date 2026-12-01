/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveFourPointBasisReplay

/-! # Ordered four-point basis and the nonconstant point-class coefficient -/

@[expose] public section
namespace AxiomaticGWTest.GKM.PrimitiveFourPointBasisReplay
open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients
open EquivariantCalibrationReplay (request)
open PrimitiveFourPoint (degree degree_relabel)
open AxiomaticGW.GKM.PrimitiveFourPointBasisReplay

/-- The unsorted toric insertion order pt, H, H, pt follows from the checked H,H,pt,pt row. -/
theorem unsorted_plane (u : Fin 3 → Coefficient) :
    degree .plane 0 u (fun n ↦ (request .plane).restrictions.col
      ((![2, 1, 1, 2] : Fin 4 → Fin 3) n)) = 1 := by
  let e := Equiv.swap (0 : Fin 4) 2
  have h : (![2, 1, 1, 2] : Fin 4 → Fin 3) = Plane.states 12 ∘ e := by decide +kernel
  rw [h]
  refine (degree_relabel .plane 0 u (fun n ↦ (request .plane).restrictions.col (Plane.states 12 n))
    e).trans ((Plane.accepted 0 12 u).trans ?_)
  norm_num [Plane.claim, Plane.fraction, Plane.numerators, Plane.denominators, embed_C]

/-- The point quadruple retains its x² coefficient in the full equivariant field. -/
theorem plane_points : Plane.fraction (Plane.claim 0 14) = x^2 - 3*x*y + 3*y^2 ∧
    Plane.fraction (Plane.claim 0 14) ≠ 2*x^2 - 3*x*y + 3*y^2 := by
  have hp : Plane.fraction (Plane.claim 0 14) = x^2 - 3*x*y + 3*y^2 := by
    norm_num [Plane.claim, Plane.fraction, Plane.numerators, Plane.denominators,
      embed_C, embed_X_zero, embed_X_one]
    ring
  refine ⟨hp, ?_⟩
  rw [hp]
  intro h
  apply pow_ne_zero 2 x_ne_zero
  linear_combination -h

end AxiomaticGWTest.GKM.PrimitiveFourPointBasisReplay
