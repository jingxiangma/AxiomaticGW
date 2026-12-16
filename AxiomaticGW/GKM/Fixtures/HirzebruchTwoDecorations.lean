/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoAmplitude

/-! # Recovering every decorated coefficient from the exceptional graph

In degree two a connected exceptional support has a common sheet number
at every flag. For a unit insertion, the only factors beyond the constant
monomial are the linear Hodge term and the outgoing flag powers. Reversing
the outgoing tangent contributes one minus sign per power.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients
open SingleCoverInventory (Incidence)

/-- First cover degree. Both inventories below certify that every edge
has this positive degree, including both edges in a parallel pair. -/
def sheetNumber (row : Incidence) : ℕ := (row.2.headD (0, 0, 0)).2.2

/-- Parity of the flag powers at the opposite endpoint in vertex order. -/
def oppositeParity (r : Bool) (row : Incidence) (flags : List (List ℕ)) : ℕ :=
  ((row.1.zip flags).map fun v ↦
    if v.1.2.1 = (if r then 1 else 3) then v.2.sum else 0).sum % 2

/-- Coefficient at Hodge exponent h with total flag power n and sign
determined by the parity at the opposite endpoint. -/
def graphCoefficient (r : Bool) (row : Incidence) (h n parity : ℕ) : Coefficient :=
  let p := if r then 3 else 1
  graphConstant r row * (-pointTangentSum p / pointEuler p)^h *
    (-1)^parity / ((wallWeight r : Coefficient) / sheetNumber row)^n

/-- The one-marked format records only the elliptic flags. In the parallel
cycle the Hodge exponent and the list of powers are both trivial. -/
theorem OneMarked.flag_data : ∀ (r : Bool) (i : Fin 8),
    let row := incidence r i
    sheetNumber row = (if i.val < 2 then 2 else 1) ∧
    (∀ e ∈ row.2, e.2.2 = sheetNumber row) ∧
    (∀ p ∈ orders i, (p.1 ≠ 0 ∨ p.2 ≠ []) →
      (row.1.filter fun v ↦ v.1 == 1).map (·.2.1) = [if r then 3 else 1]) := by
  decide +kernel

/-- The pair format retains one list per vertex. Check the lengths
before zipping, even where a flag contributes exponent zero. -/
theorem TwoMarked.flag_data : ∀ (r : Bool) (i : Fin 20),
    let row := TwoMarked.incidence r i
    sheetNumber row = (if i.val < 4 then 2 else 1) ∧
    (∀ e ∈ row.2, e.2.2 = sheetNumber row) ∧
    (∀ p ∈ TwoMarked.orders r i, p.2.length = row.1.length ∧
      TwoMarked.sign i p.2 = oppositeParity r row p.2 ∧
      (p.1 ≠ 0 → (row.1.filter fun v ↦ v.1 == 1).map (·.2.1) = [if r then 3 else 1])) := by
  decide +kernel

/-- All one-marked coefficients in producer order, including the unit terms. -/
theorem OneMarked.expansion_graph (r : Bool) (i : Fin 8) :
    expansion (wallWeight r) (transverse r) i =
      (orders i).map fun p ↦ (p.1, p.2, graphCoefficient r (incidence r i) p.1 p.2.sum 0) := by
  rw [expansion]
  apply List.map_congr_left
  rintro ⟨h, flags⟩ _
  simp only [graphCoefficient, OneMarked.constant_eq, pointTangentSum_near, pointEuler_near,
    (OneMarked.flag_data r i).1, pow_zero, mul_one]
  split <;> simp only [Nat.cast_ofNat, Nat.cast_one, div_one]

/-- All two-marked coefficients in producer order. Every vertex is
counted in the sign, including the opposite rational center. -/
theorem TwoMarked.expansion_graph (r : Bool) (i : Fin 20) :
    TwoMarked.expansion r (wallWeight r) (transverse r) i =
      (TwoMarked.orders r i).map fun p ↦ (p.1, p.2, graphCoefficient r
        (TwoMarked.incidence r i) p.1 p.2.flatten.sum
        (oppositeParity r (TwoMarked.incidence r i) p.2)) := by
  rw [TwoMarked.expansion]
  apply List.map_congr_left
  rintro ⟨h, flags⟩ hp
  have hsign := ((TwoMarked.flag_data r i).2.2 _ hp).2.1
  simp only [graphCoefficient, TwoMarked.constant_eq, pointTangentSum_near, pointEuler_near,
    (TwoMarked.flag_data r i).1, hsign]
  split <;> simp only [Nat.cast_ofNat, Nat.cast_one, div_one]

end AxiomaticGW.GKM.HirzebruchTwoWindow
