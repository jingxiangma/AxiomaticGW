/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalAncestors
public import AxiomaticGW.GKM.Fixtures.GenusTwoDegreeZeroReplay

/-! # Numerical checks for the genus-two classical cotangent integrals -/

@[expose] public section
namespace AxiomaticGWTest.GKM.GenusTwoClassicalAncestors
open AxiomaticGW GKM EquivariantCoefficients GenusTwoClassicalAncestors

/-- All three independently released native values for the cotangent-square unit
request agree in the exact character field before ordinary specialization. -/
theorem native_second :
    value .plane (fun _ ↦ 1) 2 = (GenusTwoDegreeZeroReplay.Plane.values 0 : Coefficient) ∧
    value .hirzebruchOne (fun _ ↦ 1) 2 =
      (GenusTwoDegreeZeroReplay.OneBlowup.values 0 : Coefficient) ∧
    value .blowupTwo (fun _ ↦ 1) 2 =
      (GenusTwoDegreeZeroReplay.TwoBlowups.values 0 : Coefficient) := by
  norm_num [unit_second, SurfaceTarget.blowups, GenusTwoDegreeZeroReplay.Plane.values,
    GenusTwoDegreeZeroReplay.OneBlowup.values, GenusTwoDegreeZeroReplay.TwoBlowups.values]

/-- The plane origin tests the signed tangent convention at every contributing power. -/
example :
    weight .plane 0 1 = -(x⁻¹+y⁻¹)/2880 ∧
    weight .plane 0 2 = 7*(x*y)*(x⁻¹+y⁻¹)^2/5760 ∧
    weight .plane 0 3 = -(x+y)/480 ∧ weight .plane 0 4 = x*y/1152 := by
  let u := EllipticClassicalDiagonal.tangent .plane 0 0
  let v := EllipticClassicalDiagonal.tangent .plane 0 1
  have hs : u + v = x + y := (EllipticClassicalDiagonal.tangent_frame .plane 0).1.symm
  have he : u * v = x * y := (EllipticClassicalDiagonal.tangent_frame .plane 0).2.symm
  have hi : u⁻¹ + v⁻¹ = x⁻¹ + y⁻¹ := by
    rw [inv_add_inv (EllipticClassicalDiagonal.tangent_ne_zero .plane 0 0)
      (EllipticClassicalDiagonal.tangent_ne_zero .plane 0 1), hs, he,
      inv_add_inv x_ne_zero y_ne_zero]
  change -(u⁻¹+v⁻¹)/2880 = _ ∧ 7*(u*v)*(u⁻¹+v⁻¹)^2/5760 = _ ∧
    -(u+v)/480 = _ ∧ u*v/1152 = _
  rw [hi, he, hs]
  exact ⟨rfl, rfl, rfl, rfl⟩

end AxiomaticGWTest.GKM.GenusTwoClassicalAncestors
