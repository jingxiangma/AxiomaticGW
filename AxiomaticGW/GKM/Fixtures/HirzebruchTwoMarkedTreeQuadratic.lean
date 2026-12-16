/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTreeQuadraticFrame
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTreeHigher
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTreeWeights

/-! # The seven tree contributions in codimension two

The constant flag moment multiplies the quadratic Bernoulli graph. The
linear flag terms multiply its divisor. Four additional corolla coefficients
come from the flags alone and include the section terms at both simple
covers. The frame uses raw gluing maps before any tautological relations.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedTreeQuadratic

open EquivariantCoefficients (Coefficient)
open EquivariantCalibrationReplay (request accepted)
open EllipticClassicalDiagonal (diagonal)
open GenusTwoLocalizationClass (stable)
open HirzebruchTwoMarkedDegree (part)
open HirzebruchTwoMarkedDoubleCover (near halfWeight)
open HirzebruchTwoMarkedTrees (layer)
open HirzebruchTwoMarkedTreeLinear (psiCoeff kappaCoeff layer_zero layer_one)
open HirzebruchTwoMarkedSum (moment)
open HirzebruchTwoMarkedKappa (centerLayer leafLayer)
open HirzebruchTwoWindow (wallWeight transverse pointEuler pointEuler_near)
open HodgeBoundarySquareRows (columns half)
open MarkedProjectorDegrees (homogeneous)
open StrataModule (basis)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "e" => StateSpaceCertificate.Request.euler (request X)
local notation "st" => stable 1

/-- The flag terms of degree two occupy the first four columns in the
order κ₂, κ₁², ψκ₁, ψ². -/
def flagWeight (r : Bool) : Fin 7 → Fin 17 → Coefficient :=
  let w := (wallWeight r : Coefficient)
  let p (j : Fin 17) (a : Coefficient) : Fin 17 → Coefficient := Pi.single j a
  ![p 0 (1 / (w / 2) ^ 3), p 3 (1 / (w / 2) ^ 2),
    p 0 (1 / w ^ 3), p 3 (1 / w ^ 2), p 3 (1 / w ^ 2),
    p 0 (11 / w ^ 4) + p 1 (1 / w ^ 4),
    p 0 (1 / w ^ 3) + p 2 (1 / w ^ 3) + p 3 (4 / w ^ 3)]

/-- Coefficients before multiplication by the edge amplitude and the old
marking restriction. The Euler normalization cancels in every summand. -/
def weight (r : Bool) (i : Fin 7) (j : Fin 17) : Coefficient :=
  let b := -(transverse (!r) / ((wallWeight r : Coefficient) * transverse r)) / 12
  moment r (i.castAdd 8) * (144 * b ^ 2 * (half j : Coefficient)) +
    b * (psiCoeff r i * psiColumn j + kappaCoeff r i * kappaColumn j) +
    flagWeight r i j

variable {C : StableCurveCohomology Coefficient}

/-- The full classical contribution is the Bernoulli square on the
seventeen-column frame, with zero coefficient on κ₂. -/
theorem projector_square (Z : StrataRealization C 2 (Fin 1)) (i : Fin 4) :
    homogeneous X i Z 2 = e i • (144 * (diagonal X i) ^ 2) •
      ∑ j, (half j : Coefficient) • Z.map (basis (columns j)) := by
  have he := (accepted X).euler_ne_zero i
  rw [(accepted X).euler_eq] at he
  rw [homogeneous, ← GenusTwoClassicalQuadratic.complete_frame,
    Finset.sum_image (fun _ _ _ _ h ↦ GenusTwoClassicalQuadratic.columns_injective h),
    Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MarkedClassicalWeights.quadratic_weight X i _
    (GenusTwoClassicalQuadratic.columns_codimension j).le,
    ← GenusTwoClassicalQuadratic.columns_eq, smul_smul, smul_smul]
  congr 1
  change GenusTwoClassicalQuadratic.weight (e i) (diagonal X i) 1
    (GenusTwoClassicalQuadratic.decorations (GenusTwoClassicalQuadratic.representative j)) = _
  rw [GenusTwoClassicalQuadratic.weight_eq _ _ _ he]
  ring

variable {I : StableCurveIntegration C} {P : PsiClasses C}
    {F : CurveClassCohFT Coefficient (Fin 4 → Coefficient) (X).Curve (X).effective C}
    (G : PrimitiveCubicRealization.Geometry X F P I)
    {A : ∀ g S, [Fintype S] → StrataRealization C g S}
    (L : GiventalKappaRealization.Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)

local notation "U" => G.elliptic.forget
local notation "Z" => A 2 (Fin 1)
local notation "ψ" => P.psi 2 _ st 0
local notation "κ" => P.kappa U 2 _ st

include L

/-- The center contributes κ₁² + 11κ₂ and the leaf contributes
κ₂ + ψκ₁ + 4ψ², each with its own wall power. -/
theorem layer_two (r : Bool) (i : Fin 7) :
    layer U P r i 2 = ∑ j, flagWeight r i j • (Z).map (basis (columns j)) := by
  have hc : centerLayer U P 2 = κ 1 ^ 2 + (11 : Coefficient) • κ 2 := by
    rw [centerLayer, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [G.dilaton, zero_add, Nat.reduceAdd, Algebra.smul_def, map_ofNat]
    ring
  have hl : leafLayer U P 2 = κ 2 + ψ * κ 1 + (4 : Coefficient) • ψ ^ 2 := by
    rw [leafLayer, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [G.dilaton, zero_add, Nat.reduceAdd, pow_zero, pow_one, Algebra.smul_def, map_ofNat]
    ring
  fin_cases i <;> simp +decide [layer, flagWeight, halfWeight, hc, hl, Pi.add_apply, add_smul,
    Finset.sum_add_distrib, kappa_two L, kappa_square L, psi_kappa L, psi_square L,
    div_eq_mul_inv, ← inv_pow]
  all_goals
    simp only [Algebra.smul_def, map_mul, map_ofNat]
    ring

variable (hA : MarkedProjectorComparison.Compatible G (A 2 (Fin 1)))

include hA in
/-- Every oriented tree has a quadratic class in the raw seventeen-column
frame. The coefficients retain graph multiplicities before integration. -/
theorem quadratic (r : Bool) (i : Fin 7) :
    part 2 (HirzebruchTwoMarkedLoci.smooth U P F r i) =
      ∑ j : Fin 17, weight r i j • (Z).map (basis (columns j)) := by
  have he : e (near r) = (wallWeight r : Coefficient) * transverse r := by
    rw [← pointEuler_near, pointEuler, dif_pos (by cases r <;> decide),
      SurfaceReplay.OneBlowup.accepted.euler_eq]
    cases r <;> rfl
  have hn := (accepted X).euler_ne_zero (near r)
  rw [(accepted X).euler_eq] at hn
  have h1 : homogeneous X (near r) Z 1 =
      e (near r) • diagonal X (near r) • divisor Z := by
    rw [HirzebruchTwoMarkedTreeLinear.divisor G L hA, divisor,
      HodgeLoopSeparatingProduct.rawGraph5_eq_rawGraph4, HirzebruchTwoMarkedDivisors.psi L,
      HirzebruchTwoMarkedDivisors.kappa L, HirzebruchTwoMarkedDivisors.loop L,
      HirzebruchTwoMarkedDivisors.separating L]
  rw [HirzebruchTwoMarkedTreeHigher.quadratic G L hA, ← he]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
  rw [projector_square, h1, HirzebruchTwoMarkedTreeLinear.constant G L hA,
    layer_zero G, layer_one G, layer_two G L, smul_mul_assoc, one_mul,
    smul_comm (moment r _) (e _), mul_smul_comm, mul_smul_comm, mul_smul_comm,
    mul_one, ← smul_add, ← smul_add, inv_smul_smul₀ hn, add_mul,
    smul_mul_assoc, smul_mul_assoc, psi_divisor L, kappa_divisor L,
    HirzebruchTwoMarkedTreeWeights.diagonal_near]
  simp only [weight, add_smul, mul_smul, smul_add, Finset.smul_sum, Finset.sum_add_distrib]

end AxiomaticGW.GKM.HirzebruchTwoMarkedTreeQuadratic
