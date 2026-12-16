/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedSupport
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoAmplitude

/-! # The fundamental scalar sum for the one-marked exceptional double

The native graph constant already includes the leading smoothing denominators.
The remaining flag moments multiply that constant before summing the two
orientations. The calculation here is an identity of equivariant coefficients.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedSum

open EquivariantCoefficients HirzebruchTwoWindow
open HirzebruchTwoMarkedSupport (incidence)

/-- Fundamental flag factors relative to the leading smoothing denominators.
The last eight supports have a node after stabilization. -/
def moment (r : Bool) : Fin 15 → Coefficient :=
  let w := (wallWeight r : Coefficient)
  ![3 / (w / 2), 1, 3 / w, 1, 1, 18 / w ^ 2, 4 / w, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The fixed point carrying the original marking, in the order of the support table. -/
def image (r : Bool) (i : Fin 15) : Fin 4 :=
  if i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 5 ∨ i = 7 ∨ i = 8 ∨ i = 10 ∨ i = 11 ∨ i = 13 then
    (if r then 3 else 1)
  else (if r then 1 else 3)

/-- Replacing the elliptic vertex of a tree by a genus-two vertex adds one
Euler factor. The edges, smoothing denominators and symmetries stay fixed. -/
theorem tree (r : Bool) (i : Fin 7) :
    graphConstant r (incidence r (i.castAdd 8)) =
      (wallWeight r : Coefficient) * transverse r *
        (moving (wallWeight r) (transverse r) i.castSucc /
          leadingDenominator (wallWeight r) i.castSucc) := by
  rw [← OneMarked.constant_eq, ← pointEuler_near, graphConstant, graphConstant,
    HirzebruchTwoMarkedSupport.symmetry_eq, ← OneMarked.symmetry, OneMarked.symmetry_eq]
  cases r <;> fin_cases i <;>
    simp +decide [HirzebruchTwoMarkedSupport.incidence, HirzebruchTwoWindow.incidence,
      HirzebruchTwoMarkedSupport.symmetry, vertexConstant, constantSource, List.zipIdx] <;> ring

/-- The restriction depends on the endpoint carrying the old marking. -/
theorem marking (r : Bool) (a : Fin 4 → Coefficient) (i : Fin 7) :
    (∑ j, SurfaceFrames.OneBlowup.request.restrictions (image r (i.castAdd 8)) j * a j) =
      atMark (a 0 + transverse r * a 2) (a 0 + transverse (!r) * a 2) i.castSucc := by
  have val (b : Bool) :
      (∑ j, restriction b j * a j) = a 0 + transverse b * a 2 := by
    cases b <;> simp +decide [restriction, transverse, SurfaceFrames.OneBlowup.request,
      Fin.sum_univ_succ, Matrix.cons_val_three]
  rw [← val, ← val]
  cases r <;> fin_cases i <;> rfl

/-- Sum the seven trees rooted at the genus-two vertex at one end of the wall. -/
theorem oriented_sum (r : Bool) (a : Fin 4 → Coefficient) :
    let w := (wallWeight r : Coefficient)
    let t := transverse r
    let p := a 0 + t * a 2
    let q := a 0 + transverse (!r) * a 2
    (∑ i : Fin 15, graphConstant r (incidence r i) *
      (∑ j, SurfaceFrames.OneBlowup.request.restrictions (image r i) j * a j) * moment r i) =
      t ^ 2 / w ^ 3 * ((w - t) * q - (t + 4 * w) * p) := by
  have zero (i : Fin 8) : moment r (i.natAdd 7) = 0 := by fin_cases i <;> rfl
  rw [Fin.sum_univ_add (a := 7) (b := 8)]
  simp only [tree, marking, zero, mul_zero, Finset.sum_const_zero, add_zero]
  simp +decide [moment, moving, leadingDenominator, atMark, Fin.sum_univ_succ]
  field_simp [Units.ne_zero (wallWeight r)]
  ring

/-- The two ordered orientations cancel the wall denominator after all
graph symmetries and the restriction of the marked state have been included. -/
theorem sum_eq (a : Fin 4 → Coefficient) :
    (∑ r : Bool, ∑ i : Fin 15, graphConstant r (incidence r i) *
      (∑ j, SurfaceFrames.OneBlowup.request.restrictions (image r i) j * a j) * moment r i) =
      -a 0 - 3 * (x + y) * a 2 := by
  simp only [Fintype.sum_bool, oriented_sum, wallWeight, Units.val_mk0, transverse,
    Bool.not_true, Bool.not_false]
  field_simp [x_sub_y_ne_zero, y_sub_x_ne_zero]
  ring

end AxiomaticGW.GKM.HirzebruchTwoMarkedSum
