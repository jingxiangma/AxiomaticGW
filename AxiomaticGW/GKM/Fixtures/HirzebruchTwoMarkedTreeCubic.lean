/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTreeCubicProducts
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTreeQuadratic

/-! # The seven tree contributions in codimension three

The unnormalized cubic frame receives four contributions. The classical
Bernoulli term carries the constant flag moment. Insertions from the two
intermediate flag layers raise quadratic graphs into the cubic frame.
The cubic flags alone leave five possible corolla decorations.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedTreeCubic

open EquivariantCoefficients (Coefficient)
open EquivariantCalibrationReplay (request accepted)
open EllipticClassicalDiagonal (diagonal)
open GenusTwoLocalizationClass (stable)
open GenusTwoClassicalCubic (cubicLog)
open GenusTwoClassicalCubicRows (columns triple)
open HirzebruchTwoMarkedDegree (part)
open HirzebruchTwoMarkedDoubleCover (near halfWeight)
open HirzebruchTwoMarkedTrees (layer)
open HirzebruchTwoMarkedTreeLinear (psiCoeff kappaCoeff layer_zero layer_one)
open HirzebruchTwoMarkedTreeQuadratic (divisor psiColumn kappaColumn)
open HirzebruchTwoMarkedSum (moment)
open HirzebruchTwoMarkedKappa (centerLayer leafLayer)
open HirzebruchTwoWindow (wallWeight transverse pointEuler pointEuler_near)
open HodgeBoundarySquareRows (half)
open MarkedProjectorDegrees (homogeneous)
open StrataModule (basis)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "e" => StateSpaceCertificate.Request.euler (request X)
local notation "st" => stable 1

/-- Cubic flags before multiplication by the graph amplitude. -/
def flagWeight (r : Bool) : Fin 7 → Fin 49 → Coefficient :=
  let w := (wallWeight r : Coefficient)
  let p (j : Fin 49) (a : Coefficient) : Fin 49 → Coefficient := Pi.single j a
  ![p 0 (1 / (w / 2) ^ 4), p 6 (1 / (w / 2) ^ 3),
    p 0 (1 / w ^ 4), p 6 (1 / w ^ 3), p 6 (1 / w ^ 3),
    p 0 (12 / w ^ 5) + p 1 (2 / w ^ 5),
    p 0 (1 / w ^ 4) + p 3 (1 / w ^ 4) + p 5 (1 / w ^ 4) + p 6 (4 / w ^ 4)]

/-- Quadratic flags multiplied by the normalized classical divisor. -/
def second (r : Bool) (i : Fin 7) (d : Fin 49) : Coefficient :=
  let f := HirzebruchTwoMarkedTreeQuadratic.flagWeight r i
  f 0 * kappaTwoDivisor d + f 1 * kappaPush kappaColumn d +
    f 2 * psiPush kappaColumn d + f 3 * psiPush psiColumn d

/-- Each term in the flag and classical convolution after Euler cancellation. -/
def weight (r : Bool) (i : Fin 7) (d : Fin 49) : Coefficient :=
  let w := (wallWeight r : Coefficient)
  let t := transverse r
  let b := -(transverse (!r) / (w * t)) / 12
  let c := (w⁻¹ ^ 3 + t⁻¹ ^ 3) / 360
  moment r (i.castAdd 8) * (b ^ 3 * (triple d : Coefficient) +
    c * (GenusTwoClassicalCubicRows.cubic d : Coefficient)) +
    144 * b ^ 2 * (psiCoeff r i * psiPush (fun j ↦ (half j : Coefficient)) d +
      kappaCoeff r i * kappaPush (fun j ↦ (half j : Coefficient)) d) +
    b * second r i d + flagWeight r i d

private theorem euler_near (r : Bool) : e (near r) =
    (wallWeight r : Coefficient) * transverse r := by
  rw [← pointEuler_near, pointEuler, dif_pos (by cases r <;> decide),
    SurfaceReplay.OneBlowup.accepted.euler_eq]
  cases r <;> rfl

theorem cubicLog_near (r : Bool) :
    cubicLog X (near r) = ((wallWeight r : Coefficient)⁻¹ ^ 3 + (transverse r)⁻¹ ^ 3) / 360 := by
  have symm (a b : Coefficient) (ha : a ≠ 0) (hb : b ≠ 0) :
      a⁻¹ ^ 3 + b⁻¹ ^ 3 = ((a+b)^3 - 3*(a+b)*(a*b))/(a*b)^3 := by
    field_simp
    ring
  have hs : (request X).tangentSum (near r) =
      (wallWeight r : Coefficient) + transverse r := by
    cases r <;> simp only [wallWeight, Units.val_mk0, transverse, sub_add_cancel] <;> rfl
  have hf := EllipticClassicalDiagonal.tangent_frame X (near r)
  have hn := EllipticClassicalDiagonal.tangent_ne_zero X (near r)
  rw [cubicLog, ClassicalBernoulliLoop.logWeight_three, symm _ _ (hn 0) (hn 1),
    ← hf.1, ← hf.2, hs, euler_near,
    symm _ _ (wallWeight r).ne_zero (HirzebruchTwoWindow.transverse_ne r)]

variable {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} {P : PsiClasses C}
    {F : CurveClassCohFT Coefficient (Fin 4 → Coefficient) (X).Curve (X).effective C}
    (G : PrimitiveCubicRealization.Geometry X F P I)
    {A : ∀ g S, [Fintype S] → StrataRealization C g S}
    (L : GiventalKappaRealization.Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)

local notation "U" => G.elliptic.forget
local notation "Z" => A 2 (Fin 1)
local notation "ψ" => P.psi 2 _ st 0
local notation "κ" => P.kappa U 2 _ st

include L

/-- The classical coefficient is the sum of the linear generator cubed
and the third logarithm, with the respective raw graph factors. -/
theorem projector_cube (i : Fin 4) :
    homogeneous X i Z 3 = e i • ∑ d, ((diagonal X i) ^ 3 * (triple d : Coefficient) +
      cubicLog X i * (GenusTwoClassicalCubicRows.cubic d : Coefficient)) •
        (Z).map (basis (columns d)) := by
  have he := (accepted X).euler_ne_zero i
  rw [(accepted X).euler_eq] at he
  rw [homogeneous, MarkedCubicFrame.sum_eq L, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have h := (MarkedCubicFrame.columns_codimension d).le
  rw [← GenusTwoClassicalCubic.columns_eq, TautologicalStratum.codimension_mk] at h
  rw [← GenusTwoClassicalCubic.columns_eq, MarkedClassicalWeights.cubic_weight X i _ _ h,
    GenusTwoClassicalCubic.weight_eq _ _ _ _ he, smul_smul]
  congr 1
  ring

/-- The center contains both orders of the two unmerged positive κ
indices. The separate section terms are included in the κ₃ and ψ³ factors. -/
theorem layer_three (r : Bool) (i : Fin 7) :
    layer U P r i 3 = ∑ d, flagWeight r i d • (Z).map (basis (columns d)) := by
  have hc : centerLayer U P 3 = (12 : Coefficient) • κ 3 +
      (2 : Coefficient) • (κ 1 * κ 2) := by
    rw [centerLayer, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [G.dilaton, zero_add, Nat.reduceAdd, Algebra.smul_def, map_ofNat]
    ring
  have hl : leafLayer U P 3 = κ 3 + ψ * κ 2 + ψ ^ 2 * κ 1 +
      (4 : Coefficient) • ψ ^ 3 := by
    rw [leafLayer, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [G.dilaton, zero_add, Nat.reduceAdd, pow_zero, pow_one, Algebra.smul_def, map_ofNat]
    ring
  fin_cases i <;> simp +decide [layer, flagWeight, halfWeight, hc, hl, Pi.add_apply, add_smul,
    Finset.sum_add_distrib, ← kappa_three L, ← kappa_pair L, ← psi_kappa_two L,
    ← psi_square_kappa L, ← psi_cube L, div_eq_mul_inv, ← inv_pow]
  all_goals
    simp only [Algebra.smul_def, map_mul, map_ofNat]
    ring

open HirzebruchTwoMarkedTreeQuadratic
  (layer_two kappa_two kappa_square psi_kappa psi_square psi_divisor kappa_divisor projector_square)

/-- Only the four corollas of the quadratic flag layer have a coefficient. -/
private theorem layer_two_support (r : Bool) (i : Fin 7) :
    layer U P r i 2 =
      let f := HirzebruchTwoMarkedTreeQuadratic.flagWeight r i
      f 0 • κ 2 + f 1 • (κ 1 ^ 2) + f 2 • (ψ * κ 1) + f 3 • (ψ ^ 2) := by
  have hz (j : Fin 13) : HirzebruchTwoMarkedTreeQuadratic.flagWeight r i (j.natAdd 4) = 0 := by
    have hj (v : Fin 17) (hv : v.val < 4) : j.natAdd 4 ≠ v := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_natAdd] at this
      omega
    fin_cases i <;> simp +decide [HirzebruchTwoMarkedTreeQuadratic.flagWeight,
      Pi.single_eq_of_ne (hj 0 (by decide)), Pi.single_eq_of_ne (hj 1 (by decide)),
      Pi.single_eq_of_ne (hj 2 (by decide)), Pi.single_eq_of_ne (hj 3 (by decide))]
  rw [layer_two G L, Fin.sum_univ_add (a := 4) (b := 13), Fin.sum_univ_four]
  simp only [hz, zero_smul, Finset.sum_const_zero, add_zero, Fin.reduceCastAdd, kappa_two L,
    kappa_square L, psi_kappa L, psi_square L]

theorem layer_two_divisor (r : Bool) (i : Fin 7) :
    layer U P r i 2 * divisor Z = ∑ d, second r i d • (Z).map (basis (columns d)) := by
  rw [layer_two_support G L]
  simp only [add_mul, smul_mul_assoc, pow_two, mul_assoc, kappa_two_divisor L,
    kappa_divisor L, psi_divisor L, psi_push L, kappa_push L, second, mul_smul,
    add_smul, Finset.smul_sum, Finset.sum_add_distrib]

variable (hA : MarkedProjectorComparison.Compatible G (A 2 (Fin 1)))

include hA in
/-- Projection of each stabilized tree into the 49 raw cubic columns.
The coefficients exclude the localization amplitude and the old insertion. -/
theorem cubic (r : Bool) (i : Fin 7) :
    part 3 (HirzebruchTwoMarkedLoci.smooth U P F r i) =
      ∑ d : Fin 49, weight r i d • (Z).map (basis (columns d)) := by
  have hn := (accepted X).euler_ne_zero (near r)
  rw [(accepted X).euler_eq] at hn
  have h1 : homogeneous X (near r) Z 1 =
      e (near r) • diagonal X (near r) • divisor Z := by
    rw [HirzebruchTwoMarkedTreeLinear.divisor G L hA, divisor,
      HodgeLoopSeparatingProduct.rawGraph5_eq_rawGraph4, HirzebruchTwoMarkedDivisors.psi L,
      HirzebruchTwoMarkedDivisors.kappa L, HirzebruchTwoMarkedDivisors.loop L,
      HirzebruchTwoMarkedDivisors.separating L]
  rw [HirzebruchTwoMarkedTreeHigher.cubic G L hA, ← euler_near]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
  rw [projector_cube G L, projector_square, h1, HirzebruchTwoMarkedTreeLinear.constant G L hA,
    layer_zero G, layer_one G, layer_three G L, smul_mul_assoc, one_mul,
    smul_comm (moment r _) (e _), mul_smul_comm, mul_smul_comm, mul_smul_comm,
    mul_smul_comm, mul_smul_comm, mul_one, ← smul_add, ← smul_add, ← smul_add,
    inv_smul_smul₀ hn, layer_two_divisor G L, add_mul, smul_mul_assoc, smul_mul_assoc,
    psi_push L, kappa_push L, HirzebruchTwoMarkedTreeWeights.diagonal_near, cubicLog_near]
  simp only [weight, add_smul, mul_smul, smul_add, Finset.smul_sum, Finset.sum_add_distrib]

end AxiomaticGW.GKM.HirzebruchTwoMarkedTreeCubic
