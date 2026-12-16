/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairFan

/-! # Calibration of a marked tail in the primitive elliptic fan

For each possible elliptic endpoint, take the difference between the two
placements of a shifted marking. Summing the two orientations of a wall
gives the four ordered placements of the attaching point and that marking.
The remaining insertion can carry an arbitrary module class at the endpoint.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairCalibration

open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration Matrix
open EllipticPairFan PrimitiveCalibrationEdges PrimitiveCalibrationPowers
open PrimitiveEllipticAllPowers (column)
open BlowupQuantumIdempotents (Index Direction)

variable (X : SurfaceTarget) (d : Direction X)

/-- An active wall has two choices of elliptic endpoint. -/
def onWall (t : Fin 3) : List (Fin 3 × Bool) :=
  if Active X d t then [(t, false), (t, true)] else []

/-- The orientations in the same wall order as the two-marked inventory. -/
def orientations : List (Fin 3 × Bool) :=
  onWall X d 0 ++ onWall X d 1 ++ onWall X d 2

/-- Regroup the labelled inventory by elliptic endpoint, keeping both markings in order. -/
theorem addresses_eq : addresses X d = (orientations X d).flatMap fun (t, rev) ↦
    [(t, rev, false, false), (t, rev, false, true),
      (t, rev, true, false), (t, rev, true, true)] := by
  simp only [addresses, EllipticCoverFan.addresses, EllipticCoverFan.onWall, orientations,
    onWall, List.flatMap_append]
  split_ifs <;> rfl

variable (j : Index X) (a : ℕ) (B : Index X → Coefficient)

/-- The outgoing flag changes sign on reversal, while the moving factor keeps its
table orientation. The coincident placement contributes only at power zero. -/
def summand (z : Fin 3 × Bool) : Coefficient :=
  let p := elliptic X (z.1, z.2, false, false)
  let q := opposite X (z.1, z.2, false, false)
  let w := if z.2 then -tangent X z.1 else tangent X z.1
  let E := (presentation X).weights d z.1 * tangent X z.1
  E * (w^a * (request X).restrictions q j - 0^a * (request X).restrictions p j) * B p

private theorem onWall_sum (t : Fin 3) :
    ((onWall X d t).map (summand X d j a B)).sum =
      if Active X d t then
        let v := (presentation X).pairs t
        let w := tangent X t
        placements ((presentation X).weights d t * w) w 0 a
          (B v.left) (B v.right)
          ((request X).restrictions v.left j) ((request X).restrictions v.right j)
      else 0 := by
  obtain ⟨hl, hr, _⟩ := wall_endpoints X t
  by_cases h : Active X d t
  · simp only [onWall, if_pos h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, summand, elliptic, opposite, Bool.false_eq_true, ↓reduceIte, hl, hr,
      placements, pow_zero]
    ring
  · simp only [onWall, if_neg h, List.map_nil, List.sum_nil]

/-- The oriented sum contracts a raised calibration column with the remaining
endpoint functional, dividing by the fixed-point Euler class exactly once. -/
theorem contraction :
    ((orientations X d).map (summand X d j a B)).sum =
      ∑ i, ((request X).restrictions *ᵥ column X d a j) i * (B i / (request X).euler i) := by
  have he (i : Index X) : (request X).euler i ≠ 0 := by
    have hn := (accepted X).euler_ne_zero i
    rw [(accepted X).euler_eq] at hn
    exact hn
  rw [PrimitiveEllipticAllPowers.contraction, localization, Fin.sum_univ_three]
  simp only [orientations, List.map_append, List.sum_append, onWall_sum, mul_div_cancel₀ _ (he _),
    Matrix.col_apply]

/-- The same contraction before applying any linear test to the residual class.
Separate the elliptic endpoints by testing the scalar identity at each projector. -/
theorem module_contraction {M : Type*} [AddCommMonoid M] [Module Coefficient M]
    (y : Index X → M) :
    ((orientations X d).map fun z ↦
      summand X d j a B z • y (elliptic X (z.1, z.2, false, false))).sum =
      ∑ i, (((request X).restrictions *ᵥ column X d a j) i *
        (B i / (request X).euler i)) • y i := by
  let test := fun (i t : Index X) ↦ if i = t then B t else 0
  have regroup (xs : List (Fin 3 × Bool)) :
      (xs.map fun z ↦ summand X d j a B z • y (elliptic X (z.1, z.2, false, false))).sum =
        ∑ i, (xs.map (summand X d j a (test i))).sum • y i := by
    induction xs with
    | nil => simp only [List.map_nil, List.sum_nil, zero_smul, Finset.sum_const_zero]
    | cons z xs ih =>
      simp only [List.map_cons, List.sum_cons, add_smul, Finset.sum_add_distrib, ih]
      congr 1
      simp only [summand, test, mul_ite, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
  rw [regroup]
  apply Finset.sum_congr rfl
  intro i _
  rw [contraction]
  simp only [test, ite_div, zero_div, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

end AxiomaticGW.GKM.EllipticPairCalibration
