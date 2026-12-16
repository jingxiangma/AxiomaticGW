/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedLoopQuadraticWeights
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedSepQuadraticWeights
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTreeQuadraticTotal
import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedBoundaryWeights

/-! # Quadratic boundary coefficients at twice the exceptional curve

The six separating and two nonseparating slots use the same raw graph
frame as the seven trees. Keep both orientations until the marking,
graph constants and node factors have all been included.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedBoundaryQuadraticTotal

open EquivariantCoefficients
open HirzebruchTwoWindow (graphConstant wallWeight transverse)
open HirzebruchTwoMarkedSupport (incidence)
open HirzebruchTwoMarkedSum (image)
open HirzebruchTwoMarkedBoundaryWeights (constants marking weights)
open HirzebruchTwoMarkedTreeQuadraticTotal (η single_eq)
open HodgeBoundarySquareRows (columns)
open StrataModule (basis)

/-- The last two slots are the two placements of the old mark on the parallel cycle. -/
def coeff (r : Bool) (i : Fin 8) (d : Fin 17) : Coefficient :=
  Fin.addCases (fun k : Fin 6 ↦ HirzebruchTwoMarkedSepQuadraticWeights.coeff r k d)
    (fun k : Fin 2 ↦ HirzebruchTwoMarkedLoopQuadraticWeights.coeff r k d) i

/-- All eight boundary layers in the same ordered frame. -/
theorem quadratic {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {S : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    {A : ∀ g T, [Fintype T] → StrataRealization C g T}
    (L : GiventalKappaRealization.Laws A U S N P)
    (G : EllipticPairVolumes.Geometry U S N P) (r : Bool) (i : Fin 8) :
    HirzebruchTwoMarkedBoundaryHigher.layers P U S N r 1 i =
      ∑ j, coeff r i j • (A 2 (Fin 1)).map (basis (columns j)) := by
  refine Fin.addCases (m := 6) (n := 2) (fun k ↦ ?_) (fun k ↦ ?_) i
  · simp only [coeff, Fin.addCases_left, HirzebruchTwoMarkedSepQuadraticWeights.quadratic L G]
  · simp only [coeff, Fin.addCases_right, HirzebruchTwoMarkedLoopQuadraticWeights.quadratic L G]

/-- Sum the eight boundary terms in a fixed orientation, with the marked
state restricted to the actual endpoint and all graph factors included. -/
def total (r : Bool) (a : Fin 4 → Coefficient) (d : Fin 17) : Coefficient :=
  ∑ i : Fin 8, (graphConstant r (incidence r (i.natAdd 7)) *
    ∑ j, SurfaceFrames.OneBlowup.request.restrictions (image r (i.natAdd 7)) j * a j) *
    coeff r i d

/-- After adding both orientations only the order-four wall denominator
remains. The four corolla columns have no boundary contribution. -/
def combined (a : Fin 4 → Coefficient) (d : Fin 17) : Coefficient :=
  let s := x ^ 2 + y ^ 2
  let v := x * y
  let c := a 0
  let b := (x + y) * a 2
  let l := 4 * (4*s - 15*v) * c
  let m := 4 * (4*s - 3*v) * c
  let n := 4 * (2*s + 5*v) * c
  ((-l + 72*v*b) * η 4 d + (l + 24*v*b) * η 5 d +
    (m - 504*v*b) * η 6 d - (m + 24*v*b) * η 7 d -
    (l + 8*(s + 3*v)*b) * η 8 d + (m + 8*(s + 57*v)*b) * η 9 d -
    2*v*c * η 10 d - (44*v*c + 48*v*b) * η 11 d +
    2*v*c * η 12 d + 44*v*c * η 13 d -
    (n + 4*(s + 3*v)*b) * η 14 d - (n + 12*v*b) * η 15 d -
    v*c * η 16 d) / (96 * (x-y) ^ 4)

/-- Sum the sixteen oriented contributions without specializing the column. -/
theorem sum_eq (a : Fin 4 → Coefficient) (d : Fin 17) :
    (∑ r : Bool, total r a d) = combined a d := by
  simp only [Fintype.sum_bool, total, Fin.sum_univ_add (a := 6) (b := 2),
    coeff, Fin.addCases_left, Fin.addCases_right, constants, marking]
  simp only [weights, transverse, Bool.not_true, wallWeight, Units.val_mk0, Nat.succ_eq_add_one,
    Nat.reduceAdd, Fin.isValue, HirzebruchTwoMarkedSepQuadraticWeights.coeff,
    HirzebruchTwoMarkedSepQuadraticWeights.row, add_zero, zero_sub, neg_mul, sub_neg_eq_add,
    zero_add, inv_pow, Pi.single_zero, sub_self, zero_div, Matrix.cons_val', Pi.add_apply,
    single_eq, one_mul, Matrix.cons_val_fin_one, Fin.sum_univ_succ, Fin.reduceCastAdd,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one, Matrix.cons_val_one,
    Fin.succ_one_eq_two, Matrix.cons_val, Fin.reduceSucc, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, HirzebruchTwoMarkedLoopQuadraticWeights.coeff, Fin.reduceNatAdd,
    Bool.not_false, combined]
  rw [← neg_sub x y]
  field_simp [x_sub_y_ne_zero, x_ne_zero, y_ne_zero]
  ring

end AxiomaticGW.GKM.HirzebruchTwoMarkedBoundaryQuadraticTotal
