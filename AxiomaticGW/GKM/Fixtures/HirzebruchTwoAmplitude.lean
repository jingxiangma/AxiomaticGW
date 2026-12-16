/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoWallEuler
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoWallFactors
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoOneSymmetry
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairRaw

/-! # Constant terms from the native moving factors on the exceptional double

Use the positive edge multiplicities, the tangent Euler class at each
image and the actual marked valences. A genus-zero tip and a node have
different unstable conventions. At stable vertices take the constant
term of the smoothing and Hodge series before integrating any class.
These formulas are for the exceptional incidences in the two archives.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients
open SingleCoverInventory (Incidence)

/-- Source factor at zero flag powers and zero Hodge degree. The first
two rational cases are the unstable tip and the unstable node. -/
def constantSource (g marks : ℕ) (euler : Coefficient)
    (flags : List Coefficient) : Coefficient :=
  if g = 0 then
    (match flags with
    | [z] => if marks = 0 then z else if marks = 1 then 1 else z⁻¹
    | [z, z'] => if marks = 0 then (z + z')⁻¹ else (z * z')⁻¹
    | _ => flags.prod⁻¹) / euler
  else euler^(g - 1) / flags.prod

/-- Tangent normalization and constant source term at one vertex.
The flag weights are the outgoing tangent divided by the sheet number. -/
def vertexConstant (r : Bool) (row : Incidence) (v : (ℕ × ℕ × List ℕ) × ℕ) :
    Coefficient :=
  let p := v.1.2.1
  let w := (wallWeight r : Coefficient)
  let u := if p = (if r then 3 else 1) then w else -w
  let incident := row.2.filter fun e ↦ decide (v.2 = e.1 ∨ v.2 = e.2.1)
  let flags := incident.map fun e ↦ u / e.2.2
  pointEuler p ^ incident.length *
    constantSource v.1.1 v.1.2.2.length (pointEuler p) flags

/-- The coefficient of the unit monomial, before insertion restrictions.
The graph and deck denominator is applied once, including on parallel edges. -/
def graphConstant (r : Bool) (row : Incidence) : Coefficient :=
  (row.2.map fun e ↦ wallFactor e.2.2).prod *
    (row.1.zipIdx.map (vertexConstant r row)).prod / TwoMarked.symmetryOf row

set_option maxHeartbeats 1700000 in
-- Reduce the literal incidence filters and normalize all 16 rational functions.
/-- Recover the constant monomial from the wall and both endpoint tables
on every one-marked graph. -/
theorem OneMarked.constant_eq (r : Bool) (i : Fin 8) :
    graphConstant r (incidence r i) =
      moving (wallWeight r) (transverse r) i / leadingDenominator (wallWeight r) i := by
  unfold graphConstant
  rw [← OneMarked.symmetry, OneMarked.symmetry_eq]
  have hw : (wallWeight r : Coefficient) ≠ 0 := Units.ne_zero _
  have ht := transverse_ne r
  have hf := wall_total_ne r
  rw [add_comm] at hf
  have h₁ := pointEuler_near r
  have h₂ := pointEuler_far r
  have e₁ := wallFactor_one r
  have e₂ := wallFactor_two r
  cases r <;> simp at h₁ h₂ <;> fin_cases i <;>
    simp +decide [incidence, moving, leadingDenominator, vertexConstant,
      constantSource, List.zipIdx, e₁, e₂, h₁, h₂] <;>
    field_simp <;> ring

set_option maxHeartbeats 1700000 in
-- Both orientations require field normalization for each of the 20 placements.
/-- Recover the constant monomial from the wall and both endpoint tables
on every two-marked graph. -/
theorem TwoMarked.constant_eq (r : Bool) (i : Fin 20) :
    graphConstant r (TwoMarked.incidence r i) =
      TwoMarked.moving (wallWeight r) (transverse r) i /
        TwoMarked.denominator (wallWeight r) i := by
  unfold graphConstant
  rw [← TwoMarked.symmetry, TwoMarked.symmetry_eq]
  have hw : (wallWeight r : Coefficient) ≠ 0 := Units.ne_zero _
  have ht := transverse_ne r
  have hf := wall_total_ne r
  rw [add_comm] at hf
  have h₁ := pointEuler_near r
  have h₂ := pointEuler_far r
  have e₁ := wallFactor_one r
  have e₂ := wallFactor_two r
  cases r <;> simp at h₁ h₂ <;> fin_cases i <;>
    simp +decide [TwoMarked.incidence, TwoMarked.moving, TwoMarked.denominator, vertexConstant,
      constantSource, List.zipIdx, e₁, e₂, h₁, h₂] <;>
    field_simp <;> ring

end AxiomaticGW.GKM.HirzebruchTwoWindow
