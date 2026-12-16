/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTreeWeights
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedBoundaryWeights
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedWeights

/-! # The first positive codimension of the marked 2E fan

Keep the four divisor coefficients distinct throughout the calculation.
The two wall orientations reduce to a common rational function and an
additional κ term from the exceptional coordinate of the insertion.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedFanLinear

open EquivariantCoefficients
open HirzebruchTwoWindow (graphConstant wallWeight transverse)
open HirzebruchTwoMarkedSupport (incidence)
open HirzebruchTwoMarkedSum (image moment)
open HirzebruchTwoMarkedLoci (stabilized)
open HirzebruchTwoMarkedDegree (part)
open HirzebruchTwoMarkedDoubleCover (near)
open HirzebruchTwoMarkedTreeLinear (psiCoeff kappaCoeff)
open HirzebruchTwoMarkedTreeWeights (total classical_eq psi_eq kappa_eq)
open HirzebruchTwoMarkedBoundaryLinear (coefficient)
open HirzebruchTwoMarkedBoundaryWeights (loop_eq sep_eq)
open HirzebruchTwoMarkedWeights (loopWeight weights)
open EllipticClassicalDiagonal (diagonal)
open LoopSeparatingGysin (loopPush separatingPush)
open MarkedProjectorLow (divisors)
open GenusTwoLocalizationClass (stable)
open scoped TensorProduct

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "V" => Fin 4 → Coefficient
local notation "R" => SurfaceFrames.OneBlowup.request.restrictions

variable (r : Bool) (a : V)

/-- The five sources of the four divisor coefficients in one orientation.
The classical correction affects all four. -/
def oriented : Fin 4 → Coefficient :=
  let w := (wallWeight r : Coefficient)
  let t := transverse r
  let u := transverse (!r)
  let p := a 0 + t * a 2
  let q := a 0 + u * a 2
  let c := -(u * t) / (12 * w ^ 4) * ((w - t) * q - (t + 4 * w) * p)
  let l := t ^ 2 * u / (2 * w ^ 4) * (p + 6 * q)
  let k := t ^ 2 / (2 * w ^ 4) * ((2 * t - 7 * u) * p - 2 * t * q)
  let b := t ^ 2 * u / (4 * w ^ 4) * p
  let s := t * u / (2 * w ^ 4) * ((8 * t + 6 * u) * p - 5 * u * q)
  ![l - c, k + c, c / 2 + b, c + s]

theorem sum_eq (d : Fin 4) : ∑ r : Bool, oriented r a d = weights a d := by
  fin_cases d <;>
    simp +decide [oriented, weights, loopWeight, wallWeight, transverse] <;>
    field_simp [x_sub_y_ne_zero, y_sub_x_ne_zero] <;> ring

variable {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} {P : PsiClasses C}
    {F : CurveClassCohFT Coefficient V (X).Curve (X).effective C}
    (G : PrimitiveCubicRealization.Geometry X F P I)
    (hd : ∀ i, HirzebruchTwoMarkedElliptic.Disjoint F i)
    {A : ∀ g S, [Fintype S] → StrataRealization C g S}
    (L : GiventalKappaRealization.Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)
    (hA : MarkedProjectorComparison.Compatible G (A 2 (Fin 1)))

local notation "U" => G.elliptic.forget
local notation "S" => G.elliptic.sep
local notation "N" => G.elliptic.irr
local notation "Z" => A 2 (Fin 1)
local notation "ψ" => P.psi 2 _ (stable 1) 0
local notation "κ" => P.kappa U 2 _ (stable 1) 1
local notation "lp" => loopPush N 1
local notation "sp" => separatingPush S (1 ⊗ₜ[Coefficient] 1)

private def factor (i : Fin 15) : Coefficient :=
  graphConstant r (incidence r i) * ∑ j, R (image r i) j * a j

include hd in
private theorem boundary :
    (∑ i : Fin 8, factor r a (i.natAdd 7) •
      part 1 (stabilized U P S N F r (i.natAdd 7))) =
    let w := (wallWeight r : Coefficient)
    let t := transverse r
    let u := transverse (!r)
    let p := a 0 + t * a 2
    let q := a 0 + u * a 2
    (t * u / (2 * w ^ 4) * ((8 * t + 6 * u) * p - 5 * u * q)) • sp +
      (t ^ 2 * u / (4 * w ^ 4) * p) • lp := by
  have hb (i : Fin 8) :
      part 1 (stabilized U P S N F r (i.natAdd 7)) =
        (if i.val < 6 then coefficient r i else 0) • sp +
        (if i.val < 6 then 0 else coefficient r i) • lp := by
    rw [stabilized, Fin.addCases_right, HirzebruchTwoMarkedBoundaryLinear.linear G hd]
    split <;> simp only [zero_smul, add_zero, zero_add]
  simp only [hb, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul, factor,
    sep_eq, loop_eq]

include L hA in
private theorem trees :
    (∑ i : Fin 7, factor r a (i.castAdd 8) •
      part 1 (stabilized U P S N F r (i.castAdd 8))) =
    (total r a (fun i ↦ moment r (i.castAdd 8)) * diagonal X (near r)) •
      (-ψ + κ + (1/2 : Coefficient) • lp + sp) +
      total r a (psiCoeff r) • ψ + total r a (kappaCoeff r) • κ := by
  simp only [stabilized, Fin.addCases_left, HirzebruchTwoMarkedTreeLinear.linear G L hA,
    Finset.sum_add_distrib, total, factor, smul_add, smul_neg, smul_smul, ← mul_assoc,
    ← Finset.sum_smul, ← Finset.sum_mul, Finset.sum_neg_distrib]

include hd L hA

/-- Collect the labelled graph terms before summing the two wall orientations. -/
private theorem oriented_eq :
    (∑ i : Fin 15, factor r a i • part 1 (stabilized U P S N F r i)) =
    ∑ d, oriented r a d • (Z).map (StrataModule.basis (divisors d)) := by
  rw [Fin.sum_univ_add (a := 7) (b := 8), trees r a G L hA, boundary r a G hd,
    classical_eq, psi_eq, kappa_eq]
  simp only [HirzebruchTwoMarkedDivisors.divisor L, Fin.sum_univ_four, oriented,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [smul_add, smul_neg, smul_smul, sub_smul, add_smul, ← mul_div_assoc, mul_one]
  abel

/-- The full fixed sum in its four divisor columns, with no tests or integration. -/
theorem linear : part 1 (HirzebruchTwoMarkedComparison.fan G a) =
    ∑ d, weights a d • (Z).map (StrataModule.basis (divisors d)) := by
  simp only [HirzebruchTwoMarkedComparison.fan, HirzebruchTwoMarkedLoci.fromRows,
    map_sum, map_smul]
  change (∑ r, ∑ i, factor r a i • part 1 (stabilized U P S N F r i)) = _
  simp only [fun r ↦ oriented_eq r a G hd L hA]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_eq]

end AxiomaticGW.GKM.HirzebruchTwoMarkedFanLinear
